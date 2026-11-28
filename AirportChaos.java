package cp3lab;

import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.io.OutputStream;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.LocalDateTime;
import java.time.ZoneOffset;
import java.time.format.DateTimeFormatter;
import java.time.format.DateTimeParseException;
import java.time.format.ResolverStyle;
import java.util.ArrayList;
import java.util.List;
import java.util.Random;

public class AirportChaos {

    // Main 1: loaded airport data, used by all flight commands
    static Airport airport;

    // Main 2: trace switch, used to show probes, tree paths and sorting passes
    static boolean trace = false;

    // Main 3: waiting emergency flight, used by the ACCEPT command
    static Flight offer;

    // =====================================================================
    // TIME
    // =====================================================================

    // Time 1: date format, used to read and print timestamps
    static final DateTimeFormatter FORMAT =
            DateTimeFormatter.ofPattern("uuuu-MM-dd HH:mm").withResolverStyle(ResolverStyle.STRICT);

    // Time 2: text to minutes, used to compare times as numbers
    static long toMinutes(String text) {
        try {
            return LocalDateTime.parse(text, FORMAT).toEpochSecond(ZoneOffset.UTC) / 60;
        } catch (DateTimeParseException e) {
            throw new IllegalArgumentException("bad date/time '" + text + "' (use yyyy-MM-dd HH:mm)");
        }
    }

    // Time 3: minutes to text, used when printing
    static String toText(long minutes) {
        return LocalDateTime.ofEpochSecond(minutes * 60, 0, ZoneOffset.UTC).format(FORMAT);
    }

    // =====================================================================
    // FLIGHT
    // =====================================================================

    // Flight 1: one flight record, used by the hash table and the runway trees
    static class Flight {
        // Flight 2: basic details, used to identify and display the flight
        String id, airline, origin, destination, runway;

        // Flight 3: times in minutes, used to compare flights and find conflicts
        long start, end;

        // Flight 4: first start time, used to limit delays and for analysis
        long originalStart;

        // Flight 5: priority (1 is highest), used to decide who is moved first
        int priority;

        // Flight 6: SCHEDULED, DELAYED or CANCELLED, used to track what happened
        String status = "SCHEDULED";

        // Flight 7: constructor, used to create a flight
        Flight(String id, String airline, String origin, String destination,
               String runway, long start, long end, int priority) {
            this.id = id;
            this.airline = airline;
            this.origin = origin;
            this.destination = destination;
            this.runway = runway;
            this.start = start;
            this.end = end;
            this.originalStart = start;
            this.priority = priority;
        }

        // Flight 8: text form, used when printing a flight
        public String toString() {
            return id + " " + airline + " " + origin + "->" + destination + " " + runway + " "
                    + toText(start) + " to " + toText(end) + " P" + priority + " " + status;
        }
    }

    // Flight 9: input checker, used to build a flight from CSV or command values
    static Flight makeFlight(String id, String airline, String origin, String destination,
                             String runway, String start, String end, String priority) {
        if (!id.matches("[A-Za-z0-9]+")) throw new IllegalArgumentException("bad flight ID '" + id + "'");
        if (airline.isEmpty() || origin.isEmpty() || destination.isEmpty())
            throw new IllegalArgumentException("airline and airports cannot be empty");
        runwayIndex(runway);
        long s = toMinutes(start), e = toMinutes(end);
        if (s >= e) throw new IllegalArgumentException("start must be before end");
        if (!priority.matches("[123]")) throw new IllegalArgumentException("priority must be 1, 2 or 3");
        return new Flight(id, airline, origin, destination, runway, s, e, Integer.parseInt(priority));
    }

    // Flight 10: runway number, used to pick the correct tree (R1 is 0)
    static int runwayIndex(String runway) {
        if (!runway.matches("R[1-5]")) throw new IllegalArgumentException("runway must be R1 to R5");
        return runway.charAt(1) - '1';
    }

    // =====================================================================
    // HASH TABLE (universal hashing + linear probing)
    // =====================================================================

    static class HashTable {
        static final byte EMPTY = 0, USED = 1, DELETED = 2;
        static final long P = 2147483647L;       // big prime
        static final long Q = 1000000007L;       // keeps the key smaller than P

        // HashTable 1: slots, where we put the keys (each flight holds its flight_id)
        Flight[] slots;
        // HashTable 2: state of each slot, used to know EMPTY, USED or DELETED
        byte[] state;
        // HashTable 3: counters, used for statistics
        int used = 0, deleted = 0;
        long probes = 0, collisions = 0;
        // HashTable 4: hash numbers a and b, used by the hash formula
        final long a, b;//random numbers for universal hashing
        // HashTable 5: fill limit, used to decide when to grow
        final double maxLoad;

        HashTable() {
            this(17, 0.5);
        }

        HashTable(int size, double maxLoad) {
            slots = new Flight[size];
            state = new byte[size];
            this.maxLoad = maxLoad;
            Random r = new Random(310);          // fixed seed, same result every run
            a = 1 + r.nextInt((int) P - 1);      // 1 .. P-1
            b = r.nextInt((int) P);              // 0 .. P-1
        }

        // HashTable 6: key, used to turn the text ID into a number
        long key(String id) {
            long k = 0;
            for (char c : id.toCharArray()) k = (k * 131 + c) % Q;
            return k;
        }

        // HashTable 7: universal hash ((a*k+b) mod p) mod m, used to pick the first slot
        int hash(String id) {
            return (int) (((a * key(id) + b) % P) % slots.length);
        }

        // HashTable 8: find slot, used to locate an ID (-1 means missing)
        int findSlot(String id) {
            int i = hash(id);
            for (int step = 0; step < slots.length; step++) {
                probes++;
                if (trace) System.out.println("  probe slot " + i + " "
                        + (state[i] == EMPTY ? "EMPTY" : state[i] == DELETED ? "DELETED" : slots[i].id));
                if (state[i] == EMPTY) return -1;
                if (state[i] == USED && slots[i].id.equals(id)) return i;
                i = (i + 1) % slots.length;      // linear probing
            }
            return -1;
        }

        // HashTable 9: find, used to get a flight by its ID
        Flight find(String id) {
            int i = findSlot(id);
            return i == -1 ? null : slots[i];
        }

        // HashTable 10: insert, used to add a flight (false if the ID already exists)
        boolean insert(Flight f) {
            if (findSlot(f.id) != -1) return false;
            if (used + deleted + 1 > slots.length * maxLoad) rehash();
            int i = hash(f.id);
            if (state[i] == USED) collisions++;
            while (state[i] == USED) {
                probes++;
                i = (i + 1) % slots.length;
            }
            if (state[i] == DELETED) deleted--;  // reuse a tombstone
            slots[i] = f;
            state[i] = USED;
            used++;
            return true;
        }

        // HashTable 11: delete, used to remove an ID and leave a tombstone
        boolean delete(String id) {
            int i = findSlot(id);
            if (i == -1) return false;
            slots[i] = null;
            state[i] = DELETED;
            used--;
            deleted++;
            return true;
        }

        // HashTable 12: rehash, used to grow to a prime about twice as big and drop tombstones
        void rehash() {
            Flight[] oldSlots = slots;
            byte[] oldState = state;
            int size = nextPrime(oldSlots.length * 2);
            slots = new Flight[size];
            state = new byte[size];
            used = 0;
            deleted = 0;
            for (int i = 0; i < oldSlots.length; i++)
                if (oldState[i] == USED) insert(oldSlots[i]);
        }

        // HashTable 13: next prime, used so the table size m is always prime
        static int nextPrime(int n) {
            while (true) {
                boolean prime = n > 1;
                for (int d = 2; (long) d * d <= n && prime; d++)
                    if (n % d == 0) prime = false;
                if (prime) return n;
                n++;
            }
        }

        // HashTable 14: load factor, used to show how full the table is
        double loadFactor() {
            return (double) used / slots.length;
        }
    }

    // =====================================================================
    // RUNWAY BINARY SEARCH TREE
    // =====================================================================

    // BST 1: node, used to hold one flight inside the tree
    static class Node {
        long start, end;
        String id;
        Flight flight;
        Node left, right;

        Node(Flight f) {
            start = f.start;
            end = f.end;
            id = f.id;
            flight = f;
        }
    }

    // BST 2: tree of one runway's flights, used to keep them in time order
    static class RunwayBST {
        // BST 3: root, used as the starting point of every search
        Node root;

        // BST 4: compare, used to order by start time and then by flight ID
        int compare(long start, String id, Node n) {
            if (start != n.start) return Long.compare(start, n.start);
            return id.compareTo(n.id);
        }

        // BST 5: show step, used to print each visited node when trace is on
        void show(Node n) {
            if (trace) System.out.println("  visit " + n.id + " " + toText(n.start));
        }

        // BST 6: insert, used to add a flight to the runway
        boolean insert(Flight f) {
            if (root == null) {
                root = new Node(f);
                return true;
            }
            Node n = root;
            while (true) {
                show(n);
                int c = compare(f.start, f.id, n);
                if (c == 0) return false;
                if (c < 0) {
                    if (n.left == null) {
                        n.left = new Node(f);
                        return true;
                    }
                    n = n.left;
                } else {
                    if (n.right == null) {
                        n.right = new Node(f);
                        return true;
                    }
                    n = n.right;
                }
            }
        }

        // BST 7: search, used to find one flight by start time and ID
        Node search(long start, String id) {
            Node n = root;
            while (n != null) {
                show(n);
                int c = compare(start, id, n);
                if (c == 0) return n;
                n = (c < 0) ? n.left : n.right;
            }
            return null;
        }

        // BST 8: delete, used to remove a cancelled or moved flight
        boolean delete(long start, String id) {
            if (search(start, id) == null) return false;
            root = delete(root, start, id);
            return true;
        }

        // BST 9: delete helper, used to reconnect the tree after removing a node
        private Node delete(Node n, long start, String id) {
            int c = compare(start, id, n);
            if (c < 0) {
                n.left = delete(n.left, start, id);
            } else if (c > 0) {
                n.right = delete(n.right, start, id);
            } else {
                // BST 10: zero or one child, used to replace the node with its child
                if (n.left == null) return n.right;
                if (n.right == null) return n.left;

                // BST 11: two children, used to replace the node with the next flight
                Node next = n.right;
                while (next.left != null) next = next.left;
                n.start = next.start;
                n.end = next.end;
                n.id = next.id;
                n.flight = next.flight;
                n.right = delete(n.right, next.start, next.id);
            }
            return n;
        }

        // BST 12: predecessor, used to get the flight just before a time
        Node predecessor(long start, String id) {
            Node n = root, best = null;
            while (n != null) {
                show(n);
                if (compare(start, id, n) > 0) {
                    best = n;
                    n = n.right;
                } else {
                    n = n.left;
                }
            }
            if (trace) System.out.println("  predecessor = " + (best == null ? "none" : best.id));
            return best;
        }

        // BST 13: successor, used to get the flight just after a time
        Node successor(long start, String id) {
            Node n = root, best = null;
            while (n != null) {
                show(n);
                if (compare(start, id, n) < 0) {
                    best = n;
                    n = n.left;
                } else {
                    n = n.right;
                }
            }
            if (trace) System.out.println("  successor = " + (best == null ? "none" : best.id));
            return best;
        }

        // BST 14: conflicts, used to find flights that overlap a time slot
        List<Flight> conflicts(long start, long end) {
            List<Flight> found = new ArrayList<>();

            // BST 15: earlier neighbor, used to catch a flight still on the runway
            Node before = predecessor(start, "");
            if (before != null && before.end > start) found.add(before.flight);

            // BST 16: later neighbors, used to catch flights starting inside the slot
            Node after = successor(start, "");
            while (after != null && after.start < end) {
                found.add(after.flight);
                after = successor(after.start, after.id);
            }
            return found;
        }

        // BST 17: inorder list, used to show runway flights in time order
        List<Flight> list() {
            List<Flight> out = new ArrayList<>();
            inorder(root, out);
            return out;
        }

        private void inorder(Node n, List<Flight> out) {
            if (n == null) return;
            inorder(n.left, out);
            out.add(n.flight);
            inorder(n.right, out);
        }

        // BST 18: range search, used to get flights starting from "from" up to "to"
        List<Flight> range(long from, long to) {
            List<Flight> out = new ArrayList<>();
            range(root, from, to, out);
            return out;
        }

        private void range(Node n, long from, long to, List<Flight> out) {
            if (n == null) return;
            if (n.start >= from) range(n.left, from, to, out);
            if (n.start >= from && n.start < to) out.add(n.flight);
            if (n.start < to) range(n.right, from, to, out);
        }

        // BST 19: height, used to show how balanced the tree is
        int height(Node n) {
            return n == null ? 0 : 1 + Math.max(height(n.left), height(n.right));
        }
    }

    // =====================================================================
    // AIRPORT (keeps the hash table and trees together)
    // =====================================================================

    static class Airport {
        // Airport 1: registry, used to find any flight by ID
        HashTable registry = new HashTable();
        // Airport 2: one tree per runway, used to hold active flights
        RunwayBST[] runways = new RunwayBST[5];
        // Airport 3: all flights in file order, used for sorting and analysis
        List<Flight> all = new ArrayList<>();
        // Airport 4: simulation day start, used by the analysis buckets
        long day = -1;

        Airport() {
            for (int i = 0; i < 5; i++) runways[i] = new RunwayBST();
        }

        // Airport 5: tree picker, used to get the tree of a runway
        RunwayBST tree(String runway) {
            return runways[runwayIndex(runway)];
        }

        // Airport 6: required flight, used to show an error for a missing ID
        Flight get(String id) {
            Flight f = registry.find(id);
            if (f == null) throw new IllegalArgumentException("flight " + id + " not found");
            return f;
        }

        // Airport 7: add, used to insert a flight only if the ID and slot are free
        void add(Flight f) {
            if (registry.find(f.id) != null) throw new IllegalArgumentException("duplicate ID " + f.id);
            boolean active = !f.status.equals("CANCELLED");
            if (active) {
                List<Flight> clash = tree(f.runway).conflicts(f.start, f.end);
                if (!clash.isEmpty())
                    throw new IllegalArgumentException(f.id + " conflicts with " + ids(clash));
            }
            registry.insert(f);
            if (active) tree(f.runway).insert(f);
            all.add(f);
            long date = Math.floorDiv(f.originalStart, 1440) * 1440;   // midnight of this flight's day
            if (day < 0 || date < day) day = date;                      // keep the earliest date
        }

        // Airport 8: cancel, used to free the slot but keep the record
        void cancel(Flight f) {
            if (f.status.equals("CANCELLED")) throw new IllegalArgumentException(f.id + " is already cancelled");
            tree(f.runway).delete(f.start, f.id);
            f.status = "CANCELLED";
        }

        // Airport 9: remove, used to delete a flight completely
        void remove(String id) {
            Flight f = get(id);
            if (!f.status.equals("CANCELLED")) tree(f.runway).delete(f.start, f.id);
            registry.delete(id);
            all.remove(f);
        }

        // Airport 10: reschedule, used to move a flight to a new start time
        void reschedule(String id, long newStart) {
            Flight f = get(id);
            if (f.status.equals("CANCELLED")) throw new IllegalArgumentException(id + " is cancelled");
            long length = f.end - f.start;
            RunwayBST t = tree(f.runway);
            t.delete(f.start, f.id);                       // remove using the OLD time
            List<Flight> clash = t.conflicts(newStart, newStart + length);
            if (!clash.isEmpty()) {
                t.insert(f);                               // put it back
                throw new IllegalArgumentException("new time conflicts with " + ids(clash));
            }
            f.start = newStart;
            f.end = newStart + length;
            f.status = newStart > f.originalStart ? "DELAYED" : "SCHEDULED";
            t.insert(f);
        }
    }

    // Airport 11: ID list, used to print conflicting flights
    static String ids(List<Flight> flights) {
        StringBuilder s = new StringBuilder();
        for (Flight f : flights) s.append(s.length() == 0 ? "" : ", ").append(f.id);
        return s.toString();
    }

    // =====================================================================
    // CSV LOADING
    // =====================================================================

    // Load 1: loader, used to read the CSV into a fresh airport
    static Airport load(String file) throws Exception {
        List<String> lines = Files.readAllLines(Path.of(file), StandardCharsets.UTF_8);
        String header = "flight_id,airline,origin,destination,runway,start_time,end_time,priority,status";
        // some editors (e.g. Excel) add an invisible BOM character at the start of a CSV
        if (lines.isEmpty() || !lines.get(0).replace("\uFEFF", "").trim().equals(header))
            throw new IllegalArgumentException("wrong CSV header");
        Airport result = new Airport();
        boolean oldTrace = trace;
        trace = false;
        try {
            for (int i = 1; i < lines.size(); i++) {
                if (lines.get(i).trim().isEmpty()) continue;
                try {
                    // Load 2: split the row, used to get the nine columns
                    String[] c = lines.get(i).split(",", -1);
                    if (c.length != 9) throw new IllegalArgumentException("expected 9 columns");
                    for (int j = 0; j < 9; j++) c[j] = c[j].trim();
                    Flight f = makeFlight(c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]);
                    if (!c[8].matches("SCHEDULED|DELAYED|CANCELLED"))
                        throw new IllegalArgumentException("bad status '" + c[8] + "'");
                    f.status = c[8];
                    result.add(f);
                } catch (IllegalArgumentException e) {
                    throw new IllegalArgumentException("line " + (i + 1) + ": " + e.getMessage());
                }
            }
        } finally {
            trace = oldTrace;
        }
        return result;
    }

    // =====================================================================
    // CRISIS SCENARIOS
    // =====================================================================

    // Recovery 0: rule numbers, used by the recovery code AND the TEST reference
    static final int MAX_DELAY = 120;   // most minutes a flight may be delayed, else CANCEL
    static final int STEP = 5;          // minutes between candidate start times

    // Recovery 1: order rule, used to move priority 1 first, then time, then ID
    static boolean comesBefore(Flight x, Flight y) {
        if (x.priority != y.priority) return x.priority < y.priority;
        if (x.originalStart != y.originalStart) return x.originalStart < y.originalStart;
        return x.id.compareTo(y.id) < 0;
    }

    // Recovery 2: insertion sort, used to put affected flights in recovery order
    static void recoveryOrder(List<Flight> list) {
        for (int i = 1; i < list.size(); i++) {
            Flight f = list.get(i);
            int j = i - 1;
            while (j >= 0 && comesBefore(f, list.get(j))) {
                list.set(j + 1, list.get(j));
                j--;
            }
            list.set(j + 1, f);
        }
    }

    // Recovery 3: runway closure (Scenario A), used to delay or cancel affected flights
    // Returns: affected, delayed, cancelled, total delay minutes
    static long[] runwayClosure(Airport ap, String runway, long from, long to) {
        RunwayBST t = ap.tree(runway);
        List<Flight> affected = t.conflicts(from, to);
        recoveryOrder(affected);

        // Recovery 4: remove all affected first, used to free their old slots
        for (Flight f : affected) t.delete(f.start, f.id);

        long delayed = 0, cancelled = 0, total = 0;
        System.out.println("RUNWAY_CLOSURE " + runway + " " + toText(from) + " to " + toText(to));
        for (Flight f : affected) {
            long length = f.end - f.start;
            long oldStart = f.start;
            String oldStatus = f.status;
            boolean placed = false;
            List<String> blockers = new ArrayList<>();

            // Recovery 5: slot search, used to try every STEP minutes up to MAX_DELAY minutes late
            for (long s = to; s - f.originalStart <= MAX_DELAY; s += STEP) {
                List<Flight> clash = t.conflicts(s, s + length);
                if (clash.isEmpty()) {
                    f.start = s;
                    f.end = s + length;
                    f.status = "DELAYED";
                    t.insert(f);
                    placed = true;
                    break;
                }
                for (Flight c : clash) if (!blockers.contains(c.id)) blockers.add(c.id);
            }

            String line = f.id + " P" + f.priority + " old " + toText(oldStart) + " " + oldStatus;
            if (placed) {
                delayed++;
                total += f.start - f.originalStart;
                line += " -> new " + toText(f.start) + " DELAYED (+" + (f.start - f.originalStart) + " min)";
            } else {
                cancelled++;
                f.status = "CANCELLED";
                line += " -> CANCELLED (no free slot within " + MAX_DELAY + " min)";
            }
            if (!blockers.isEmpty()) line += " [busy slots: " + String.join(", ", blockers) + "]";
            System.out.println(line);
        }
        System.out.println("Affected " + affected.size() + ", delayed " + delayed
                + ", cancelled " + cancelled + ", total delay " + total + " minutes");
        return new long[]{affected.size(), delayed, cancelled, total};
    }

    // Recovery 6: emergency insert (Scenario B), used to add a flight or offer a later slot
    static void emergencyInsert(Airport ap, Flight f) {
        offer = null;
        if (ap.registry.find(f.id) != null) throw new IllegalArgumentException("duplicate ID " + f.id);
        RunwayBST t = ap.tree(f.runway);
        List<Flight> clash = t.conflicts(f.start, f.end);
        if (clash.isEmpty()) {
            ap.add(f);
            System.out.println("No conflict. Inserted: " + f);
            return;
        }
        System.out.println("CONFLICT for " + f.id + " at " + toText(f.start) + ":");
        for (Flight c : clash) System.out.println("  " + c);

        // Recovery 7: later slot, used to find the earliest free time without moving others
        long length = f.end - f.start;
        long s = f.start + STEP;
        while (!t.conflicts(s, s + length).isEmpty()) s += STEP;
        System.out.println("Earliest free slot: " + toText(s) + " to " + toText(s + length));
        System.out.println("Type ACCEPT to insert " + f.id + " in that slot.");
        f.start = s;
        f.end = s + length;
        f.originalStart = s;
        offer = f;
    }

    // Recovery 8: accept, used to insert the offered emergency flight
    static void accept(Airport ap) {
        if (offer == null) throw new IllegalArgumentException("there is no offer to accept");
        ap.add(offer);
        System.out.println("Inserted: " + offer);
        offer = null;
    }

    // Recovery 9: mass cancel (Scenario C), used to cancel flights starting in a window
    static int massCancel(Airport ap, long from, long to) {
        int count = 0;
        System.out.println("MASS_CANCEL " + toText(from) + " to " + toText(to));
        for (int r = 0; r < 5; r++) {
            List<Flight> found = ap.runways[r].range(from, to);
            for (Flight f : found) {
                String old = f.status;
                ap.cancel(f);
                System.out.println(f.id + " R" + (r + 1) + " " + toText(f.start) + " " + old + " -> CANCELLED");
                count++;
            }
            System.out.println("R" + (r + 1) + " cancelled: " + found.size());
        }
        System.out.println("Total cancelled: " + count);
        return count;
    }

    // =====================================================================
    // SORTING
    // =====================================================================

    // Sort 1: counting sort, used to sort by priority and keep equal items in order
    static Flight[] countingSort(Flight[] in) {
        int[] count = new int[4];
        for (Flight f : in) count[f.priority]++;
        if (trace) System.out.println("  counts 1,2,3 = " + count[1] + ", " + count[2] + ", " + count[3]);
        for (int i = 1; i < 4; i++) count[i] += count[i - 1];   // running totals
        Flight[] out = new Flight[in.length];
        for (int i = in.length - 1; i >= 0; i--)                // backwards = stable
            out[--count[in[i].priority]] = in[i];
        return out;
    }

    // Sort 2: character of an ID, used by radix sort (0 if the ID is shorter)
    static int charAt(String id, int pos) {
        return pos < id.length() ? id.charAt(pos) : 0;
    }

    // Sort 3: LSD radix sort, used to sort by flight ID from last character to first
    static Flight[] radixSort(Flight[] in) {
        int longest = 0;
        for (Flight f : in) longest = Math.max(longest, f.id.length());
        Flight[] current = in.clone();
        for (int pos = longest - 1; pos >= 0; pos--) {
            int[] count = new int[128];
            for (Flight f : current) count[charAt(f.id, pos)]++;
            for (int i = 1; i < 128; i++) count[i] += count[i - 1];
            Flight[] out = new Flight[current.length];
            for (int i = current.length - 1; i >= 0; i--)
                out[--count[charAt(current[i].id, pos)]] = current[i];
            current = out;
            if (trace) {
                StringBuilder s = new StringBuilder("  after character " + (pos + 1) + ":");
                for (int i = 0; i < Math.min(8, current.length); i++) s.append(" ").append(current[i].id);
                System.out.println(s);
            }
        }
        return current;
    }

    // Sort 4: merge sort, used as the comparison sort in benchmarks
    static Flight[] mergeSort(Flight[] in, boolean byId) {
        if (in.length <= 1) return in.clone();
        Flight[] left = new Flight[in.length / 2];
        Flight[] right = new Flight[in.length - left.length];
        System.arraycopy(in, 0, left, 0, left.length);
        System.arraycopy(in, left.length, right, 0, right.length);
        left = mergeSort(left, byId);
        right = mergeSort(right, byId);
        Flight[] out = new Flight[in.length];
        int i = 0, j = 0;
        for (int k = 0; k < out.length; k++) {
            boolean takeLeft = j >= right.length || (i < left.length
                    && (byId ? left[i].id.compareTo(right[j].id) <= 0
                             : left[i].priority <= right[j].priority));
            out[k] = takeLeft ? left[i++] : right[j++];
        }
        return out;
    }

    // =====================================================================
    // DIVIDE AND CONQUER ANALYSIS (maximum subarray)
    // =====================================================================

    // Max 1: range result, used to hold first bucket, last bucket and total
    static class Range {
        int from, to;
        long sum;

        Range(int from, int to, long sum) {
            this.from = from;
            this.to = to;
            this.sum = sum;
        }
    }

    // Max 2: tie rule, used to pick bigger sum, then shorter, then earlier
    static Range better(Range x, Range y) {
        if (x.sum != y.sum) return x.sum > y.sum ? x : y;
        int lx = x.to - x.from, ly = y.to - y.from;
        if (lx != ly) return lx < ly ? x : y;
        return x.from <= y.from ? x : y;
    }

    // Max 3: divide and conquer, used to find the worst period in O(n log n)
    static Range maxSubarray(int[] a, int low, int high) {
        if (low == high) return new Range(low, high, a[low]);
        int mid = (low + high) / 2;
        Range left = maxSubarray(a, low, mid);
        Range right = maxSubarray(a, mid + 1, high);

        // Max 4: crossing part, used for ranges that pass through the middle
        long sum = 0, bestLeft = Long.MIN_VALUE, bestRight = Long.MIN_VALUE;
        int from = mid, to = mid + 1;
        for (int i = mid; i >= low; i--) {
            sum += a[i];
            if (sum > bestLeft) {
                bestLeft = sum;
                from = i;
            }
        }
        sum = 0;
        for (int i = mid + 1; i <= high; i++) {
            sum += a[i];
            if (sum > bestRight) {
                bestRight = sum;
                to = i;
            }
        }
        Range cross = new Range(from, to, bestLeft + bestRight);
        return better(better(left, right), cross);
    }

    // Max 5: O(n^2) version, used as the reference answer
    static Range slowMaxSubarray(int[] a) {
        Range best = new Range(0, 0, a[0]);
        for (int i = 0; i < a.length; i++) {
            long sum = 0;
            for (int j = i; j < a.length; j++) {
                sum += a[j];
                best = better(best, new Range(i, j, sum));
            }
        }
        return best;
    }

    // Max 6: buckets, used to count disrupted flights in each 5 minutes of the day
    static int[] disruptionLoad(Airport ap) {
        int[] load = new int[288];
        for (Flight f : ap.all) {
            long minute = f.originalStart - ap.day;
            if (!f.status.equals("SCHEDULED") && minute >= 0 && minute < 1440) load[(int) (minute / 5)]++;
        }
        return load;
    }

    // Max 7: analyze, used to print the worst disruption period
    static void analyze(Airport ap) {
        if (ap.all.isEmpty()) throw new IllegalArgumentException("no flights loaded");
        int[] load = disruptionLoad(ap);
        Range fast = maxSubarray(load, 0, load.length - 1);
        Range slow = slowMaxSubarray(load);
        System.out.println("Divide and conquer: " + describe(ap, fast));
        System.out.println("O(n^2) reference:   " + describe(ap, slow));
    }

    static String describe(Airport ap, Range r) {
        return "buckets " + r.from + " to " + r.to + ", " + toText(ap.day + r.from * 5L) + " to "
                + toText(ap.day + (r.to + 1) * 5L) + ", total " + r.sum;
    }

    // =====================================================================
    // MATRIX MULTIPLICATION
    // =====================================================================

    // Matrix 1: classical multiply, used as the normal O(n^3) method
    static long[][] classical(long[][] a, long[][] b) {
        int n = a.length;
        long[][] c = new long[n][n];
        for (int i = 0; i < n; i++)
            for (int k = 0; k < n; k++)
                for (int j = 0; j < n; j++)
                    c[i][j] += a[i][k] * b[k][j];
        return c;
    }

    // Matrix 2: Strassen start, used to pad to a power of 2 and crop the answer
    static long[][] strassen(long[][] a, long[][] b, int cutoff) {
        int n = a.length, size = 1;
        while (size < n) size *= 2;
        long[][] result = strassenStep(part(a, 0, 0, size), part(b, 0, 0, size), cutoff);
        return part(result, 0, 0, n);
    }

    // Matrix 3: Strassen step, used to multiply with 7 smaller products instead of 8
    static long[][] strassenStep(long[][] a, long[][] b, int cutoff) {
        int n = a.length;
        if (n <= cutoff || n == 1) return classical(a, b);       // small size cutoff
        int h = n / 2;
        long[][] a11 = part(a, 0, 0, h), a12 = part(a, 0, h, h), a21 = part(a, h, 0, h), a22 = part(a, h, h, h);
        long[][] b11 = part(b, 0, 0, h), b12 = part(b, 0, h, h), b21 = part(b, h, 0, h), b22 = part(b, h, h, h);

        // Matrix 4: seven products, used to build the four answer blocks
        long[][] m1 = strassenStep(add(a11, a22, 1), add(b11, b22, 1), cutoff);
        long[][] m2 = strassenStep(add(a21, a22, 1), b11, cutoff);
        long[][] m3 = strassenStep(a11, add(b12, b22, -1), cutoff);
        long[][] m4 = strassenStep(a22, add(b21, b11, -1), cutoff);
        long[][] m5 = strassenStep(add(a11, a12, 1), b22, cutoff);
        long[][] m6 = strassenStep(add(a21, a11, -1), add(b11, b12, 1), cutoff);
        long[][] m7 = strassenStep(add(a12, a22, -1), add(b21, b22, 1), cutoff);

        // Matrix 5: combine, used to join the blocks into one matrix
        long[][] c = new long[n][n];
        for (int i = 0; i < h; i++) {
            for (int j = 0; j < h; j++) {
                c[i][j] = m1[i][j] + m4[i][j] - m5[i][j] + m7[i][j];
                c[i][j + h] = m3[i][j] + m5[i][j];
                c[i + h][j] = m2[i][j] + m4[i][j];
                c[i + h][j + h] = m1[i][j] - m2[i][j] + m3[i][j] + m6[i][j];
            }
        }
        return c;
    }

    // Matrix 6: part, used to copy a block (missing cells stay zero)
    static long[][] part(long[][] a, int row, int col, int size) {
        long[][] out = new long[size][size];
        for (int i = 0; i < size && row + i < a.length; i++)
            for (int j = 0; j < size && col + j < a.length; j++)
                out[i][j] = a[row + i][col + j];
        return out;
    }

    // Matrix 7: add, used to add (sign 1) or subtract (sign -1) two blocks
    static long[][] add(long[][] a, long[][] b, int sign) {
        int n = a.length;
        long[][] c = new long[n][n];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                c[i][j] = a[i][j] + sign * b[i][j];
        return c;
    }

    // Matrix 8: same check, used to compare two matrices
    static boolean same(long[][] a, long[][] b) {
        if (a.length != b.length) return false;
        for (int i = 0; i < a.length; i++)
            for (int j = 0; j < a.length; j++)
                if (a[i][j] != b[i][j]) return false;
        return true;
    }

    // Matrix 9: airport position, used to find a code in the sorted list (binary search)
    static int position(List<String> codes, String code) {
        int low = 0, high = codes.size();
        while (low < high) {
            int mid = (low + high) / 2;
            if (codes.get(mid).compareTo(code) < 0) low = mid + 1;
            else high = mid;
        }
        return low;
    }

    static void addCode(List<String> codes, String code) {
        int i = position(codes, code);
        if (i == codes.size() || !codes.get(i).equals(code)) codes.add(i, code);
    }

    // Matrix 10: route matrix, used to count flights from each origin to each destination
    static void matrix(Airport ap, int cutoff) {
        List<String> codes = new ArrayList<>();
        for (Flight f : ap.all) {
            addCode(codes, f.origin);
            addCode(codes, f.destination);
        }
        int n = codes.size();
        long[][] a = new long[n][n];
        for (Flight f : ap.all) a[position(codes, f.origin)][position(codes, f.destination)]++;
        long[][] normal = classical(a, a);
        long[][] fast = strassen(a, a, cutoff);
        System.out.println("Airports: " + n + ", Strassen cutoff: " + cutoff);
        System.out.println("A x A (two-leg route count):");
        System.out.print("     ");
        for (String c : codes) System.out.printf("%5s", c);
        System.out.println();
        for (int i = 0; i < n; i++) {
            System.out.printf("%-5s", codes.get(i));
            for (int j = 0; j < n; j++) System.out.printf("%5d", normal[i][j]);
            System.out.println();
        }
        System.out.println("Classical and Strassen match: " + same(normal, fast));
    }

    // =====================================================================
    // STATIC PERFECT HASHING (FKS, two levels)
    // =====================================================================

    static final int[] RULES = {101, 107, 113, 127, 131, 149, 157, 163, 173, 181,
                                193, 211, 223, 227, 239, 251, 263, 269, 277, 283};

    static class PerfectHash {
        static final int P = 10007;              // prime bigger than every rule ID

        // Perfect 1: first level numbers, used to pick a bucket
        int a, b, m;
        // Perfect 2: second level tables, used to store each bucket without collisions
        int[][] table;
        int[] a2, b2;

        PerfectHash(int[] keys) {
            Random r = new Random(310);
            m = keys.length;
            int[] size = new int[m];
            int squares;

            // Perfect 3: first level choice, used to keep total storage small
            do {
                a = 1 + r.nextInt(P - 1);
                b = r.nextInt(P);
                size = new int[m];
                for (int k : keys) size[hash(a, b, k, m)]++;
                squares = 0;
                for (int s : size) squares += s * s;
            } while (squares > 4 * m);

            table = new int[m][];
            a2 = new int[m];
            b2 = new int[m];
            for (int i = 0; i < m; i++) {
                // Perfect 4: bucket table of size s*s, used to make collisions unlikely
                table[i] = new int[size[i] * size[i]];
                if (size[i] == 0) continue;
                boolean collision;
                do {
                    // Perfect 5: choose again, used until the bucket has no collision
                    a2[i] = 1 + r.nextInt(P - 1);
                    b2[i] = r.nextInt(P);
                    for (int j = 0; j < table[i].length; j++) table[i][j] = -1;
                    collision = false;
                    for (int k : keys) {
                        if (hash(a, b, k, m) != i) continue;
                        int j = hash(a2[i], b2[i], k, table[i].length);
                        if (table[i][j] != -1) collision = true;
                        table[i][j] = k;
                    }
                } while (collision);
            }
        }

        // Perfect 6: hash formula, used at both levels
        static int hash(int a, int b, int key, int size) {
            return (int) ((((long) a * key + b) % P) % size);
        }

        // Perfect 7: lookup, used to check a rule ID in O(1)
        boolean contains(int key) {
            if (key < 0) return false;
            int i = hash(a, b, key, m);
            if (table[i].length == 0) return false;
            return table[i][hash(a2[i], b2[i], key, table[i].length)] == key;
        }

        // Perfect 8: storage, used to report how many slots are needed
        int secondLevelSlots() {
            int total = 0;
            for (int[] t : table) total += t.length;
            return total;
        }
    }

    static void perfect(Integer extra) {
        PerfectHash h = new PerfectHash(RULES);
        System.out.println("Level 1: p=" + PerfectHash.P + " a=" + h.a + " b=" + h.b + " m=" + h.m);
        for (int i = 0; i < h.m; i++)
            if (h.table[i].length > 0)
                System.out.println("  bucket " + i + ": a=" + h.a2[i] + " b=" + h.b2[i] + " size=" + h.table[i].length);
        System.out.println("Storage: " + h.m + " first level + " + h.secondLevelSlots() + " second level slots");
        for (int k : new int[]{101, 283, 100, 300})
            System.out.println(k + (h.contains(k) ? " present" : " absent"));
        if (extra != null) System.out.println(extra + (h.contains(extra) ? " present" : " absent"));
    }

    // =====================================================================
    // BENCHMARKS
    // =====================================================================

    static final int REPEATS = 5;
    static long sink = 0;                        // keeps results from being skipped

    // Bench 1: timer, used to get the middle time of several runs in milliseconds
    static double time(Runnable work) {
        work.run();                              // warm up
        double[] t = new double[REPEATS];
        for (int i = 0; i < REPEATS; i++) {
            long begin = System.nanoTime();
            work.run();
            double ms = (System.nanoTime() - begin) / 1e6;
            int j = i - 1;
            while (j >= 0 && t[j] > ms) {
                t[j + 1] = t[j];
                j--;
            }
            t[j + 1] = ms;
        }
        return t[REPEATS / 2];
    }

    // Bench 2: made-up flights, used to measure larger sizes
    static Flight[] randomFlights(int n, Random r) {
        Flight[] out = new Flight[n];
        for (int i = 0; i < n; i++)
            out[i] = new Flight("AA" + (100000 + r.nextInt(900000)), "AA", "AAA", "BBB", "R1",
                    i * 10L, i * 10L + 5, 1 + r.nextInt(3));
        return out;
    }

    static void shuffle(Flight[] a, Random r) {
        for (int i = a.length - 1; i > 0; i--) {
            int j = r.nextInt(i + 1);
            Flight t = a[i];
            a[i] = a[j];
            a[j] = t;
        }
    }

    static long[][] randomMatrix(int n, Random r) {
        long[][] a = new long[n][n];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) a[i][j] = r.nextInt(10);
        return a;
    }

    static void benchmark() {
        boolean oldTrace = trace;
        trace = false;
        Random r = new Random(310);
        System.out.println("Java " + System.getProperty("java.version") + ", " + System.getProperty("os.name")
                + ", processors " + Runtime.getRuntime().availableProcessors() + ", repeats " + REPEATS);

        // Bench 3: hash lookups, used to compare load factors
        System.out.println("\nHash lookups (table size 16384)");
        for (double load : new double[]{0.25, 0.5, 0.75, 0.9}) {
            HashTable t = new HashTable(16384, 0.95);
            int n = (int) (16384 * load);
            for (int i = 0; i < n; i++) t.insert(new Flight("F" + i, "F", "A", "B", "R1", 0, 5, 1));
            t.probes = 0;
            for (int i = 0; i < n; i++) t.find("F" + i);
            double hit = (double) t.probes / n;
            t.probes = 0;
            for (int i = 0; i < n; i++) t.find("X" + i);
            double miss = (double) t.probes / n;
            double ms = time(() -> {
                for (int i = 0; i < n; i++) if (t.find("F" + i) != null) sink++;
            });
            System.out.printf("load %.2f: %.3f ms for %d lookups, probes found %.2f, missing %.2f%n",
                    load, ms, n, hit, miss);
        }

        // Bench 4: tree order, used to compare sorted and shuffled input
        System.out.println("\nBST insert + search");
        for (int n : new int[]{1000, 2000, 4000}) {
            Flight[] sorted = randomFlights(n, r);
            Flight[] mixed = sorted.clone();
            shuffle(mixed, r);
            for (Flight[] input : new Flight[][]{sorted, mixed}) {
                double ms = time(() -> {
                    RunwayBST t = new RunwayBST();
                    for (Flight f : input) t.insert(f);
                    for (Flight f : input) if (t.search(f.start, f.id) != null) sink++;
                });
                System.out.printf("n=%d %s: %.3f ms%n", n, input == sorted ? "sorted  " : "shuffled", ms);
            }
        }

        // Bench 5: sorting, used to compare counting and radix with merge sort
        System.out.println("\nSorting");
        for (int n : new int[]{1000, 10000, 100000}) {
            Flight[] data = randomFlights(n, r);
            System.out.printf("n=%d counting %.3f ms, merge by priority %.3f ms%n", n,
                    time(() -> sink += countingSort(data).length),
                    time(() -> sink += mergeSort(data, false).length));
            System.out.printf("n=%d radix %.3f ms, merge by ID %.3f ms%n", n,
                    time(() -> sink += radixSort(data).length),
                    time(() -> sink += mergeSort(data, true).length));
        }

        // Bench 6: matrices, used to compare classical and Strassen
        System.out.println("\nMatrix multiply (Strassen cutoff 32)");
        for (int n : new int[]{32, 64, 128, 256, 512}) {
            long[][] a = randomMatrix(n, r), b = randomMatrix(n, r);
            System.out.printf("n=%d classical %.3f ms, Strassen %.3f ms%n", n,
                    time(() -> sink += classical(a, b)[0][0]),
                    time(() -> sink += strassen(a, b, 32)[0][0]));
        }
        trace = oldTrace;
    }

    // =====================================================================
    // SELF CHECKS
    // =====================================================================

    static int passed, failed;

    static void check(String name, boolean ok) {
        if (ok) passed++;
        else failed++;
        System.out.println((ok ? "PASS " : "FAIL ") + name);
    }

    static boolean rejects(Runnable work) {
        try {
            work.run();
            return false;
        } catch (IllegalArgumentException e) {
            return true;
        }
    }

    static Flight sample(String id, String runway, long start, long end, int priority) {
        return new Flight(id, "AA", "JFK", "BOS", runway, start, end, priority);
    }

    // Check 1: quiet run, used to hide scenario printing during checks
    static <T> T quietly(java.util.function.Supplier<T> work) {
        PrintStream normal = System.out;
        System.setOut(new PrintStream(OutputStream.nullOutputStream()));
        try {
            return work.get();
        } finally {
            System.setOut(normal);
        }
    }

    // Check 2: slow reference versions, used to get expected scenario answers by
    // scanning a plain list instead of using the trees
    static boolean overlaps(long s1, long e1, long s2, long e2) {
        return s1 < e2 && s2 < e1;                          // [start, end) intervals
    }

    static List<long[]> busyTimes(Airport ap, String runway) {
        List<long[]> busy = new ArrayList<>();
        for (Flight f : ap.all)
            if (f.runway.equals(runway) && !f.status.equals("CANCELLED")) busy.add(new long[]{f.start, f.end});
        return busy;
    }

    static boolean free(List<long[]> busy, long s, long e) {
        for (long[] b : busy) if (overlaps(s, e, b[0], b[1])) return false;
        return true;
    }

    // Scenario A by list scan: returns affected, delayed, cancelled, total delay
    static long[] slowClosure(Airport ap, String runway, long from, long to) {
        List<Flight> affected = new ArrayList<>();
        List<long[]> busy = new ArrayList<>();
        for (Flight f : ap.all) {
            if (!f.runway.equals(runway) || f.status.equals("CANCELLED")) continue;
            if (overlaps(f.start, f.end, from, to)) affected.add(f);
            else busy.add(new long[]{f.start, f.end});
        }
        recoveryOrder(affected);
        long delayed = 0, cancelled = 0, total = 0;
        for (Flight f : affected) {
            long length = f.end - f.start;
            long s = to;
            while (s - f.originalStart <= MAX_DELAY && !free(busy, s, s + length)) s += STEP;
            if (s - f.originalStart <= MAX_DELAY) {
                busy.add(new long[]{s, s + length});
                delayed++;
                total += s - f.originalStart;
            } else {
                cancelled++;
            }
        }
        return new long[]{affected.size(), delayed, cancelled, total};
    }

    // Scenario B by list scan: earliest free start, trying every STEP minutes
    static long slowEarliest(Airport ap, String runway, long start, long length) {
        List<long[]> busy = busyTimes(ap, runway);
        long s = start;
        while (!free(busy, s, s + length)) s += STEP;
        return s;
    }

    // Scenario C by list scan: active flights starting in [from, to) on all runways
    static int slowMassCount(Airport ap, long from, long to) {
        int count = 0;
        for (Flight f : ap.all)
            if (!f.status.equals("CANCELLED") && f.start >= from && f.start < to) count++;
        return count;
    }

    // Check 3: runner, used by the TEST command
    static void selfCheck(String file) throws Exception {
        passed = 0;
        failed = 0;
        boolean oldTrace = trace;
        Flight oldOffer = offer;
        trace = false;

        Path temp = Files.createTempFile("flights", ".csv");
        String header = "flight_id,airline,origin,destination,runway,start_time,end_time,priority,status\n";
        String row = "A1,AA,JFK,BOS,R1,2026-11-27 09:00,2026-11-27 09:05,1,SCHEDULED\n";
        Files.writeString(temp, header + row);
        check("CSV parsing", load(temp.toString()).get("A1").end - load(temp.toString()).get("A1").start == 5);
        Files.writeString(temp, header + row + row);
        boolean duplicate = false;
        try {
            load(temp.toString());
        } catch (IllegalArgumentException e) {
            duplicate = true;
        }
        check("duplicate ID rejected", duplicate);
        Files.delete(temp);

        check("bad timestamps rejected", rejects(() -> toMinutes("2026-11-31 09:00"))
                && rejects(() -> toMinutes("9 o'clock")));

        HashTable h = new HashTable();
        for (int i = 0; i < 200; i++) h.insert(sample("H" + i, "R1", i, i + 1, 1));
        for (int i = 0; i < 200; i += 2) h.delete("H" + i);
        boolean found = true;
        for (int i = 0; i < 200; i++) found &= (h.find("H" + i) != null) == (i % 2 == 1);
        check("hash collisions, tombstones, resize",
                found && h.collisions > 0 && h.deleted > 0 && h.slots.length > 17 && !h.delete("NONE"));

        RunwayBST t = new RunwayBST();
        t.insert(sample("M", "R1", 20, 25, 1));
        t.insert(sample("L", "R1", 10, 15, 1));
        t.insert(sample("N", "R1", 30, 35, 1));
        check("predecessor and successor",
                t.predecessor(20, "M").id.equals("L") && t.successor(20, "M").id.equals("N"));
        check("touching times do not conflict", t.conflicts(15, 20).isEmpty() && t.conflicts(14, 20).size() == 1);
        check("root deletion with two children", t.delete(20, "M") && ids(t.list()).equals("L, N"));

        Airport ap = new Airport();
        ap.add(sample("X1", "R1", 100, 105, 1));
        ap.add(sample("X2", "R2", 100, 105, 1));
        check("runways are independent", ap.tree("R1").conflicts(100, 105).size() == 1);
        check("conflicting insert rejected", rejects(() -> ap.add(sample("X3", "R1", 102, 107, 1))));
        ap.reschedule("X1", 200);
        ap.cancel(ap.get("X2"));
        check("registry and trees stay together", ap.tree("R1").search(200, "X1") != null
                && ap.tree("R1").search(100, "X1") == null && ap.tree("R2").root == null
                && ap.get("X2").status.equals("CANCELLED"));

        Flight[] mixed = {sample("B2", "R1", 0, 1, 2), sample("A10", "R1", 1, 2, 1), sample("A1", "R1", 2, 3, 2)};
        Flight[] byPriority = countingSort(mixed);
        check("counting sort is stable",
                byPriority[0] == mixed[1] && byPriority[1] == mixed[0] && byPriority[2] == mixed[2]);
        Flight[] byId = radixSort(mixed);
        check("radix sort order", byId[0] == mixed[2] && byId[1] == mixed[1] && byId[2] == mixed[0]);

        Random r = new Random(1);
        boolean match = true;
        for (int run = 0; run < 200; run++) {
            int[] a = new int[1 + r.nextInt(60)];
            for (int i = 0; i < a.length; i++) a[i] = r.nextInt(4);
            Range x = maxSubarray(a, 0, a.length - 1), y = slowMaxSubarray(a);
            match &= x.from == y.from && x.to == y.to && x.sum == y.sum;
        }
        Range zero = maxSubarray(new int[288], 0, 287);
        check("max subarray matches reference", match && zero.from == 0 && zero.to == 0 && zero.sum == 0);

        boolean equal = true;
        for (int n = 1; n <= 17; n++) {
            long[][] a = randomMatrix(n, r), b = randomMatrix(n, r);
            equal &= same(classical(a, b), strassen(a, b, 1));
        }
        check("Strassen matches on odd and even sizes", equal);

        PerfectHash p = new PerfectHash(RULES);
        int present = 0;
        for (int k = 0; k <= 400; k++) if (p.contains(k)) present++;
        boolean allRules = true;
        for (int k : RULES) allRules &= p.contains(k);
        check("perfect hashing", allRules && present == RULES.length);

        // Check 4: scenario runs, used with a fresh load for each scenario.
        // The expected answer comes from the slow list-scan versions (Check 2), so the
        // checks work for any CSV (official file: A = 18/1/17/114, B = 23:20, C = 45)
        if (Files.exists(Path.of(file))) {
            long nine = toMinutes("2026-11-27 09:00");
            Airport one = load(file);
            long[] want = slowClosure(one, "R1", nine, nine + 120);
            long[] got = quietly(() -> runwayClosure(one, "R1", nine, nine + 120));
            check("Scenario A (affected " + got[0] + ", delayed " + got[1] + ", cancelled " + got[2]
                    + ", delay " + got[3] + " min)",
                    got[0] == want[0] && got[1] == want[1] && got[2] == want[2] && got[3] == want[3]);

            Airport two = load(file);
            long slot = slowEarliest(two, "R1", nine, 5);
            quietly(() -> {
                emergencyInsert(two, sample("EM90001", "R1", nine, nine + 5, 1));
                return null;
            });
            boolean okB = slot == nine
                    ? offer == null && two.registry.find("EM90001") != null       // free: inserted at once
                    : offer != null && offer.start == slot && two.registry.find("EM90001") == null;
            check("Scenario B (slot " + toText(slot) + ")", okB);

            Airport three = load(file);
            long twoPm = toMinutes("2026-11-27 14:00");
            int expected = slowMassCount(three, twoPm, twoPm + 60);
            int count = quietly(() -> massCancel(three, twoPm, twoPm + 60));
            check("Scenario C (cancelled " + count + ")", count == expected);
        } else {
            System.out.println("Scenario checks skipped: file not found: " + file);
        }

        offer = oldOffer;
        trace = oldTrace;
        System.out.println(passed + " passed, " + failed + " failed");
    }

    // =====================================================================
    // COMMANDS AND MENU
    // =====================================================================

    // CLI 1: command list, used by the numbered menu and the help text
    static final String[][] COMMANDS = {
        {"LOAD", "file"},
        {"STATS", ""},
        {"LIST_RUNWAY", "R1"},
        {"FIND", "id"},
        {"ADD", "id airline origin destination runway \"start\" \"end\" priority"},
        {"CANCEL", "id"},
        {"DELETE", "id"},
        {"RESCHEDULE", "id \"newStart\""},
        {"CHECK_CONFLICT", "R1 \"start\" \"end\""},
        {"RUNWAY_CLOSURE", "R1 \"start\" \"end\""},
        {"EMERGENCY_INSERT", "[id airline origin destination runway \"start\" \"end\" priority]"},
        {"ACCEPT", ""},
        {"MASS_CANCEL", "\"start\" \"end\""},
        {"SORT_PRIORITY", "[how many to show]"},
        {"SORT_ID", "[how many to show]"},
        {"ANALYZE", ""},
        {"MATRIX", "[cutoff]"},
        {"PERFECT", "[rule id]"},
        {"BENCHMARK", ""},
        {"TEST", "[file]"},
        {"TRACE", "ON or OFF"},
        {"EXIT", ""}
    };

    static void menu() {
        System.out.println();
        for (int i = 0; i < COMMANDS.length; i++)
            System.out.println((i + 1) + ". " + COMMANDS[i][0] + " " + COMMANDS[i][1]);
    }

    // CLI 2: argument count, used to show the correct syntax on mistakes
    static void need(String[] t, int count, String usage) {
        if (t.length != count) throw new IllegalArgumentException("usage: " + usage);
    }

    // CLI 3: date and time reader, used to join two words into one timestamp
    static long when(String[] t, int i) {
        return toMinutes(t[i] + " " + t[i + 1]);
    }

    static void window(long from, long to) {
        if (from >= to) throw new IllegalArgumentException("start must be before end");
    }

    // CLI 4: loaded check, used to stop flight commands before LOAD
    static Airport loaded() {
        if (airport == null) throw new IllegalArgumentException("LOAD a file first");
        return airport;
    }

    // CLI 5: run one line, used by both the menu and the batch file
    // Returns false when the program should stop
    static boolean run(String line) {
        String[] t = line.replace("\"", " ").trim().split("\\s+");
        String command = t[0].toUpperCase();
        try {
            switch (command) {
                case "":
                    break;
                case "LOAD": {
                    String file = line.trim().substring(4).replace("\"", "").trim();
                    if (file.isEmpty()) throw new IllegalArgumentException("usage: LOAD file");
                    airport = load(file);   // if loading fails, the old data stays
                    offer = null;
                    System.out.println("Loaded " + airport.all.size() + " flights");
                    break;
                }
                case "STATS": {
                    Airport ap = loaded();
                    int scheduled = 0, delayed = 0, cancelled = 0;
                    for (Flight f : ap.all) {
                        if (f.status.equals("SCHEDULED")) scheduled++;
                        else if (f.status.equals("DELAYED")) delayed++;
                        else cancelled++;
                    }
                    System.out.println("Flights " + ap.all.size() + ": scheduled " + scheduled
                            + ", delayed " + delayed + ", cancelled " + cancelled);
                    for (int i = 0; i < 5; i++)
                        System.out.println("R" + (i + 1) + ": active " + ap.runways[i].list().size()
                                + ", tree height " + ap.runways[i].height(ap.runways[i].root));
                    HashTable h = ap.registry;
                    System.out.printf("Hash: size %d, used %d, tombstones %d, load %.3f, collisions %d, probes %d%n",
                            h.slots.length, h.used, h.deleted, h.loadFactor(), h.collisions, h.probes);
                    System.out.println("Hash numbers: p=" + HashTable.P + " a=" + h.a + " b=" + h.b);
                    break;
                }
                case "LIST_RUNWAY": {
                    need(t, 2, "LIST_RUNWAY R1");
                    List<Flight> list = loaded().tree(t[1]).list();
                    for (Flight f : list) System.out.println(f);
                    System.out.println(list.size() + " active flights");
                    break;
                }
                case "FIND":
                    need(t, 2, "FIND id");
                    System.out.println(loaded().get(t[1]));
                    break;
                case "ADD": {
                    need(t, 11, "ADD id airline origin destination runway \"start\" \"end\" priority");
                    Flight f = makeFlight(t[1], t[2], t[3], t[4], t[5],
                            t[6] + " " + t[7], t[8] + " " + t[9], t[10]);
                    loaded().add(f);
                    System.out.println("Added: " + f);
                    break;
                }
                case "CANCEL": {
                    need(t, 2, "CANCEL id");
                    Flight f = loaded().get(t[1]);
                    loaded().cancel(f);
                    System.out.println("Cancelled: " + f);
                    break;
                }
                case "DELETE":
                    need(t, 2, "DELETE id");
                    loaded().remove(t[1]);
                    System.out.println("Deleted " + t[1]);
                    break;
                case "RESCHEDULE":
                    need(t, 4, "RESCHEDULE id \"newStart\"");
                    loaded().reschedule(t[1], when(t, 2));
                    System.out.println("Moved: " + loaded().get(t[1]));
                    break;
                case "CHECK_CONFLICT": {
                    need(t, 6, "CHECK_CONFLICT R1 \"start\" \"end\"");
                    long from = when(t, 2), to = when(t, 4);
                    window(from, to);
                    List<Flight> clash = loaded().tree(t[1]).conflicts(from, to);
                    if (clash.isEmpty()) System.out.println("No conflict");
                    for (Flight f : clash) System.out.println("Conflict: " + f);
                    break;
                }
                case "RUNWAY_CLOSURE": {
                    need(t, 6, "RUNWAY_CLOSURE R1 \"start\" \"end\"");
                    long from = when(t, 2), to = when(t, 4);
                    window(from, to);
                    runwayClosure(loaded(), t[1], from, to);
                    break;
                }
                case "EMERGENCY_INSERT": {
                    Flight f;
                    if (t.length == 1) {
                        f = makeFlight("EM90001", "EM", "JFK", "BOS", "R1",
                                "2026-11-27 09:00", "2026-11-27 09:05", "1");
                    } else {
                        need(t, 11, "EMERGENCY_INSERT id airline origin destination runway \"start\" \"end\" priority");
                        f = makeFlight(t[1], t[2], t[3], t[4], t[5],
                                t[6] + " " + t[7], t[8] + " " + t[9], t[10]);
                    }
                    emergencyInsert(loaded(), f);
                    break;
                }
                case "ACCEPT":
                    accept(loaded());
                    break;
                case "MASS_CANCEL": {
                    need(t, 5, "MASS_CANCEL \"start\" \"end\"");
                    long from = when(t, 1), to = when(t, 3);
                    window(from, to);
                    massCancel(loaded(), from, to);
                    break;
                }
                case "SORT_PRIORITY":
                case "SORT_ID": {
                    int show = t.length > 1 ? Integer.parseInt(t[1]) : 20;
                    Flight[] data = loaded().all.toArray(new Flight[0]);
                    Flight[] out = command.equals("SORT_ID") ? radixSort(data) : countingSort(data);
                    for (int i = 0; i < Math.min(show, out.length); i++) System.out.println(out[i]);
                    System.out.println("Sorted " + out.length + " flights, showing " + Math.max(0, Math.min(show, out.length)));
                    break;
                }
                case "ANALYZE":
                    analyze(loaded());
                    break;
                case "MATRIX": {
                    int cutoff = t.length > 1 ? Integer.parseInt(t[1]) : 2;
                    if (cutoff < 1) throw new IllegalArgumentException("cutoff must be at least 1");
                    matrix(loaded(), cutoff);
                    break;
                }
                case "PERFECT":
                    perfect(t.length > 1 ? Integer.valueOf(t[1]) : null);
                    break;
                case "BENCHMARK":
                    benchmark();
                    break;
                case "TEST":
                    selfCheck(t.length > 1 ? t[1] : "airport_flights.csv");
                    break;
                case "TRACE":
                    need(t, 2, "TRACE ON or OFF");
                    if (!t[1].equalsIgnoreCase("ON") && !t[1].equalsIgnoreCase("OFF"))
                        throw new IllegalArgumentException("usage: TRACE ON or OFF");
                    trace = t[1].equalsIgnoreCase("ON");
                    System.out.println("Trace " + (trace ? "on" : "off"));
                    break;
                case "HELP":
                    menu();
                    break;
                case "EXIT":
                    return false;
                default:
                    throw new IllegalArgumentException("unknown command " + t[0] + " (type HELP)");
            }
        } catch (NumberFormatException e) {
            System.out.println("Error: expected a whole number");
        } catch (java.nio.file.NoSuchFileException e) {
            System.out.println("Error: file not found: " + e.getMessage());
        } catch (Exception e) {
            System.out.println("Error: " + e.getMessage());
        }
        return true;
    }

    // Main 4: main, used to run the program on a thread with a bigger stack.
    // The runway BSTs are unbalanced, so time-sorted input makes a tree as tall as
    // the number of flights (h = n). The recursive tree methods then go thousands of
    // calls deep, which can overflow Java's small default stack.
    public static void main(String[] args) throws Exception {
        Thread worker = new Thread(null, () -> {
            try {
                start(args);
            } catch (Exception e) {
                System.out.println("Error: " + e.getMessage());
            }
        }, "airport", 512L * 1024 * 1024);           // 512 MB stack
        worker.start();
        worker.join();
    }

    // Main 5: start, used to run a batch file or the interactive menu
    static void start(String[] args) throws Exception {
        if (args.length > 0) {
            for (String line : Files.readAllLines(Path.of(args[0]), StandardCharsets.UTF_8)) {
                if (line.trim().isEmpty() || line.trim().startsWith("#")) continue;
                System.out.println("\n> " + line.trim());
                if (!run(line)) break;
            }
            return;
        }
        BufferedReader in = new BufferedReader(new InputStreamReader(System.in));
        System.out.println("AIRPORT CHAOS - type a number or a full command");
        menu();
        while (true) {
            System.out.print("\n> ");
            String line = in.readLine();
            if (line == null) break;
            line = line.trim();

            // Main 6: number choice, used to ask for the values of a menu item
            if (line.matches("\\d{1,2}")) {
                int n = Integer.parseInt(line) - 1;
                if (n < 0 || n >= COMMANDS.length) {
                    System.out.println("Error: no such menu number");
                    continue;
                }
                line = COMMANDS[n][0];
                if (!COMMANDS[n][1].isEmpty()) {
                    System.out.print("Enter " + COMMANDS[n][1] + ": ");
                    String values = in.readLine();
                    if (values != null) line += " " + values;
                }
            }
            if (!run(line)) break;
        }
    }
}
