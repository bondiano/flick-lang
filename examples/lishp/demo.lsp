;; Sample Lishp program used by the course's I/O and multi-target chapters.

(defn fact-tail (n acc)
  (if (<= n 1) acc (fact-tail (- n 1) (* n acc))))

(defn factorial (n) (fact-tail n 1))

(defn squares (n)
  (map (fn (x) (* x x)) (range 1 (+ n 1))))

(print (str "squares(5) = " (squares 5)))
(print (str "25! = " (factorial 25)))
