import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Ring.Pi
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CC2.Direct.OctetCover
namespace CC2.Direct.OctetCert
open OctetCover

/-- The quadtree over [3/10, 9/10] × [1/2, 1]. -/
def tree : Cert :=
  (.node
   (.node
    (.node
     (.node
      (.leaf 1 1 9901 0)
      (.node
       (.leaf 1 1 9703 0)
       (.node
        (.leaf 1 1 9634 0)
        (.leaf 1 1 9795 0)
        (.leaf 1 1 9686 0)
        (.leaf 1 1 9847 0))
       (.leaf 1 1 9808 0)
       (.leaf 1 1 10120 0))
      (.leaf 1 1 10110 0)
      (.node
       (.leaf 1 1 9912 0)
       (.leaf 1 1 10224 0)
       (.leaf 1 1 10016 0)
       (.leaf 1 1 10328 0)))
     (.node
      (.node
       (.node
        (.leaf 1 1 9964 0)
        (.node
         (.leaf 1 1 9945 0)
         (.leaf 1 2 13557 200)
         (.leaf 1 1 9971 0)
         (.leaf 1 1 10062 0))
        (.leaf 1 1 10016 0)
        (.node
         (.leaf 1 1 9997 0)
         (.leaf 1 1 10088 0)
         (.leaf 1 1 10023 0)
         (.leaf 1 1 10114 0)))
       (.node
        (.node
         (.leaf 1 2 13572 100)
         (.leaf 1 2 13584 0)
         (.leaf 1 2 13710 200)
         (.leaf 1 2 13724 100))
        (.leaf 1 2 14228 300)
        (.node
         (.leaf 1 2 14043 500)
         (.leaf 1 2 13961 300)
         (.leaf 1 1 10207 0)
         (.node
          (.leaf 1 1 10202 0)
          (.leaf 1 2 13850 200)
          (.leaf 1 1 10215 0)
          (.leaf 1 1 10263 0)))
        (.node
         (.leaf 1 2 13974 200)
         (.leaf 1 2 13985 100)
         (.node
          (.leaf 1 2 13903 200)
          (.leaf 1 2 13863 100)
          (.leaf 1 2 14024 300)
          (.leaf 1 2 13983 200))
         (.leaf 1 2 14350 400)))
       (.node
        (.leaf 1 1 10068 0)
        (.leaf 1 1 10247 0)
        (.leaf 1 1 10120 0)
        (.leaf 1 1 10299 0))
       (.node
        (.node
         (.leaf 1 1 10233 0)
         (.node
          (.leaf 1 1 10228 0)
          (.leaf 1 1 10276 0)
          (.leaf 1 1 10241 0)
          (.leaf 1 1 10289 0))
         (.leaf 1 1 10259 0)
         (.leaf 1 1 10355 0))
        (.node
         (.node
          (.leaf 1 2 14254 500)
          (.leaf 1 2 14209 400)
          (.leaf 1 1 10338 0)
          (.node
           (.leaf 1 1 10336 0)
           (.leaf 1 2 14098 300)
           (.leaf 1 1 10343 0)
           (.leaf 1 1 10368 0)))
         (.node
          (.leaf 1 2 14164 300)
          (.leaf 1 2 14120 200)
          (.node
           (.leaf 1 2 14127 300)
           (.leaf 1 2 14156 300)
           (.leaf 1 2 14242 400)
           (.leaf 1 2 14273 400))
          (.node
           (.leaf 1 2 14083 200)
           (.leaf 1 2 14112 200)
           (.leaf 1 2 14197 300)
           (.leaf 1 2 14227 300)))
         (.node
          (.leaf 1 1 10351 0)
          (.node
           (.leaf 1 1 10349 0)
           (.leaf 1 1 10374 0)
           (.leaf 1 1 10356 0)
           (.leaf 1 1 10381 0))
          (.leaf 1 1 10364 0)
          (.leaf 1 1 10414 0))
         (.node
          (.node
           (.leaf 1 2 14363 500)
           (.leaf 1 2 14394 500)
           (.leaf 1 1 10406 0)
           (.node
            (.leaf 1 1 10405 0)
            (.leaf 1 2 14281 400)
            (.leaf 1 1 10408 0)
            (.leaf 1 2 14396 500)))
          (.node
           (.leaf 1 2 14316 400)
           (.leaf 1 2 14347 400)
           (.node
            (.leaf 1 2 14296 400)
            (.leaf 1 2 14311 400)
            (.leaf 1 2 14412 500)
            (.leaf 1 2 14317 400))
           (.node
            (.leaf 0 1 9674 9800)
            (.leaf 0 1 9598 9600)
            (.leaf 0 1 9674 9800)
            (.leaf 0 1 9598 9600)))
          (.node
           (.leaf 1 1 10412 0)
           (.node
            (.leaf 1 1 10412 0)
            (.leaf 1 1 10424 0)
            (.leaf 1 1 10415 0)
            (.leaf 1 1 10428 0))
           (.leaf 1 1 10419 0)
           (.leaf 1 1 10444 0))
          (.node
           (.node
            (.node
             (.leaf 1 1 10424 0)
             (.leaf 1 2 14300 400)
             (.leaf 1 1 10426 0)
             (.leaf 1 1 10432 0))
            (.node
             (.leaf 0 1 9656 9800)
             (.leaf 0 1 9618 9700)
             (.leaf 0 1 9656 9800)
             (.leaf 0 1 9618 9700))
            (.node
             (.leaf 1 1 10427 0)
             (.leaf 1 1 10434 0)
             (.leaf 1 1 10429 0)
             (.leaf 1 1 10435 0))
            (.node
             (.leaf 0 1 9656 9800)
             (.leaf 0 1 9618 9700)
             (.leaf 0 1 9656 9800)
             (.leaf 0 1 9618 9700)))
           (.node
            (.leaf 0 1 9675 9800)
            (.leaf 0 1 9598 9600)
            (.leaf 0 1 9675 9800)
            (.leaf 0 1 9599 9600))
           (.node
            (.leaf 1 1 10443 0)
            (.node
             (.leaf 0 1 9656 9800)
             (.leaf 0 1 9618 9700)
             (.leaf 0 1 9656 9800)
             (.leaf 0 1 9618 9700))
            (.leaf 1 1 10447 0)
            (.node
             (.leaf 0 1 9656 9800)
             (.leaf 0 1 9618 9700)
             (.leaf 0 1 9656 9800)
             (.leaf 0 1 9618 9700)))
           (.node
            (.leaf 0 1 9675 9800)
            (.leaf 0 1 9599 9600)
            (.leaf 0 1 9675 9800)
            (.leaf 0 1 9599 9600)))))
        (.node
         (.leaf 1 1 10285 0)
         (.leaf 1 1 10381 0)
         (.leaf 1 1 10311 0)
         (.leaf 1 1 10407 0))
        (.node
         (.node
          (.leaf 1 1 10377 0)
          (.leaf 1 1 10427 0)
          (.leaf 1 1 10390 0)
          (.leaf 1 1 10440 0))
         (.node
          (.node
           (.leaf 1 1 10425 0)
           (.leaf 1 1 10450 0)
           (.leaf 1 1 10432 0)
           (.leaf 1 1 10457 0))
          (.node
           (.node
            (.leaf 1 1 10450 0)
            (.leaf 1 1 10463 0)
            (.leaf 1 1 10453 0)
            (.leaf 1 1 10466 0))
           (.node
            (.leaf 0 1 9717 9900)
            (.leaf 0 1 9599 9600)
            (.leaf 0 1 9717 9900)
            (.leaf 0 1 9599 9600))
           (.leaf 1 1 10482 0)
           (.node
            (.leaf 0 1 9717 9900)
            (.leaf 0 1 9599 9600)
            (.leaf 0 1 9717 9900)
            (.leaf 0 1 9599 9600)))
          (.leaf 1 1 10490 0)
          (.node
           (.leaf 1 1 10489 0)
           (.node
            (.leaf 0 1 9717 9900)
            (.leaf 0 1 9599 9600)
            (.leaf 0 1 9718 9900)
            (.leaf 0 1 9600 9600))
           (.leaf 1 1 10495 0)
           (.leaf 1 1 10521 0)))
         (.leaf 1 1 10506 0)
         (.node
          (.leaf 1 1 10503 0)
          (.node
           (.leaf 1 1 10502 0)
           (.leaf 1 1 10528 0)
           (.leaf 1 1 10508 0)
           (.leaf 1 1 10534 0))
          (.leaf 1 1 10516 0)
          (.leaf 1 1 10567 0)))))
      (.node
       (.node
        (.leaf 1 2 14132 0)
        (.leaf 1 2 14359 0)
        (.node
         (.leaf 1 2 13994 0)
         (.leaf 1 2 14101 0)
         (.leaf 1 2 14252 200)
         (.leaf 1 2 14259 100))
        (.node
         (.leaf 0 1 9485 8700)
         (.leaf 0 1 9253 8000)
         (.leaf 0 1 9530 8800)
         (.leaf 0 1 9297 8100)))
       (.node
        (.leaf 0 1 9529 8200)
        (.leaf 0 1 9088 6900)
        (.leaf 0 1 9669 8500)
        (.leaf 0 1 9182 7100))
       (.node
        (.node
         (.node
          (.leaf 1 2 14177 200)
          (.leaf 1 2 14131 100)
          (.leaf 1 2 14419 400)
          (.leaf 1 2 14369 300))
         (.node
          (.leaf 0 1 9478 9000)
          (.leaf 0 1 9344 8600)
          (.leaf 0 1 9479 9000)
          (.leaf 0 1 9346 8600))
         (.node
          (.node
           (.leaf 1 2 14269 300)
           (.leaf 0 1 9559 9400)
           (.node
            (.leaf 0 1 9523 9400)
            (.leaf 0 1 9490 9300)
            (.leaf 0 1 9523 9400)
            (.leaf 0 1 9490 9300))
           (.leaf 0 1 9559 9400))
          (.node
           (.leaf 0 1 9451 9100)
           (.leaf 0 1 9386 8900)
           (.leaf 0 1 9452 9100)
           (.leaf 0 1 9386 8900))
          (.node
           (.node
            (.leaf 0 1 9524 9400)
            (.leaf 0 1 9490 9300)
            (.leaf 0 1 9524 9400)
            (.leaf 0 1 9491 9300))
           (.leaf 0 1 9560 9400)
           (.node
            (.leaf 0 1 9524 9400)
            (.leaf 0 1 9491 9300)
            (.leaf 0 1 9524 9400)
            (.leaf 0 1 9491 9300))
           (.leaf 0 1 9560 9400))
          (.node
           (.leaf 0 1 9452 9100)
           (.leaf 0 1 9387 8900)
           (.leaf 0 1 9493 9200)
           (.leaf 0 1 9427 9000)))
         (.node
          (.leaf 0 1 9522 9100)
          (.leaf 0 1 9388 8700)
          (.leaf 0 1 9523 9100)
          (.leaf 0 1 9389 8700)))
        (.node
         (.leaf 0 1 9575 8900)
         (.leaf 0 1 9302 8100)
         (.leaf 0 1 9620 9000)
         (.leaf 0 1 9347 8200))
        (.node
         (.node
          (.node
           (.node
            (.leaf 0 1 9524 9400)
            (.leaf 0 1 9491 9300)
            (.leaf 0 1 9565 9500)
            (.leaf 0 1 9491 9300))
           (.leaf 0 1 9561 9400)
           (.node
            (.leaf 0 1 9566 9500)
            (.leaf 0 1 9492 9300)
            (.leaf 0 1 9566 9500)
            (.leaf 0 1 9492 9300))
           (.leaf 0 1 9602 9500))
          (.node
           (.leaf 0 1 9494 9200)
           (.leaf 0 1 9428 9000)
           (.leaf 0 1 9494 9200)
           (.leaf 0 1 9429 9000))
          (.node
           (.node
            (.leaf 0 1 9566 9500)
            (.leaf 0 1 9492 9300)
            (.leaf 0 1 9566 9500)
            (.leaf 0 1 9492 9300))
           (.leaf 0 1 9603 9500)
           (.node
            (.leaf 0 1 9566 9500)
            (.leaf 0 1 9493 9300)
            (.leaf 0 1 9566 9500)
            (.leaf 0 1 9533 9400))
           (.leaf 0 1 9603 9500))
          (.node
           (.leaf 0 1 9495 9200)
           (.leaf 0 1 9429 9000)
           (.leaf 0 1 9495 9200)
           (.leaf 0 1 9430 9000)))
         (.node
          (.leaf 0 1 9565 9200)
          (.leaf 0 1 9391 8700)
          (.leaf 0 1 9566 9200)
          (.leaf 0 1 9433 8800))
         (.node
          (.node
           (.node
            (.leaf 0 1 9567 9500)
            (.leaf 0 1 9533 9400)
            (.leaf 0 1 9567 9500)
            (.leaf 0 1 9534 9400))
           (.leaf 0 1 9603 9500)
           (.leaf 1 1 10560 0)
           (.leaf 0 1 9604 9500))
          (.node
           (.leaf 0 1 9496 9200)
           (.leaf 0 1 9431 9000)
           (.leaf 0 1 9496 9200)
           (.leaf 0 1 9431 9000))
          (.node
           (.leaf 1 1 10566 0)
           (.leaf 0 1 9604 9500)
           (.leaf 1 1 10573 0)
           (.leaf 0 1 9604 9500))
          (.node
           (.leaf 0 1 9537 9300)
           (.leaf 0 1 9432 9000)
           (.leaf 0 1 9538 9300)
           (.leaf 0 1 9472 9100)))
         (.node
          (.leaf 0 1 9567 9200)
          (.leaf 0 1 9434 8800)
          (.leaf 0 1 9568 9200)
          (.leaf 0 1 9436 8800)))
        (.node
         (.leaf 0 1 9666 9100)
         (.leaf 0 1 9391 8300)
         (.leaf 0 1 9711 9200)
         (.leaf 0 1 9435 8400)))
       (.node
        (.node
         (.leaf 0 1 9157 7600)
         (.leaf 0 1 9052 7200)
         (.leaf 0 1 9201 7700)
         (.leaf 0 1 9060 7200))
        (.leaf 0 1 9276 7300)
        (.node
         (.leaf 0 1 9207 7700)
         (.leaf 0 1 9104 7300)
         (.leaf 0 1 9252 7800)
         (.leaf 0 1 9148 7400))
        (.leaf 0 1 9370 7500)))
      (.node
       (.leaf 1 1 10572 0)
       (.node
        (.leaf 1 1 10541 0)
        (.node
         (.leaf 1 1 10532 0)
         (.node
          (.leaf 1 1 10529 0)
          (.leaf 1 1 10580 0)
          (.leaf 1 1 10542 0)
          (.leaf 1 1 10593 0))
         (.leaf 1 1 10558 0)
         (.leaf 1 1 10660 0))
        (.leaf 1 1 10593 0)
        (.node
         (.leaf 1 1 10584 0)
         (.leaf 1 1 10686 0)
         (.leaf 1 1 10610 0)
         (.leaf 1 1 10712 0)))
       (.leaf 1 1 10677 0)
       (.node
        (.leaf 1 1 10645 0)
        (.leaf 1 1 10846 0)
        (.leaf 1 1 10697 0)
        (.leaf 1 1 10898 0)))
      (.node
       (.node
        (.node
         (.node
          (.node
           (.leaf 1 1 10580 0)
           (.leaf 0 1 9646 9600)
           (.leaf 1 1 10586 0)
           (.leaf 0 1 9646 9600))
          (.node
           (.leaf 0 1 9538 9300)
           (.leaf 0 1 9473 9100)
           (.leaf 0 1 9539 9300)
           (.leaf 0 1 9473 9100))
          (.leaf 1 1 10645 0)
          (.node
           (.leaf 0 1 9539 9300)
           (.leaf 0 1 9474 9100)
           (.leaf 0 1 9540 9300)
           (.leaf 0 1 9475 9100)))
         (.node
          (.leaf 0 1 9610 9300)
          (.leaf 0 1 9477 8900)
          (.leaf 0 1 9611 9300)
          (.leaf 0 1 9478 8900))
         (.node
          (.leaf 1 1 10658 0)
          (.node
           (.leaf 0 1 9540 9300)
           (.leaf 0 1 9475 9100)
           (.leaf 0 1 9541 9300)
           (.leaf 0 1 9476 9100))
          (.leaf 1 1 10671 0)
          (.leaf 1 1 10724 0))
         (.node
          (.leaf 0 1 9612 9300)
          (.leaf 0 1 9480 8900)
          (.leaf 0 1 9654 9400)
          (.leaf 0 1 9481 8900)))
        (.node
         (.leaf 0 1 9799 9400)
         (.leaf 0 1 9440 8400)
         (.leaf 0 1 9844 9500)
         (.leaf 0 1 9484 8500))
        (.node
         (.node
          (.leaf 1 1 10684 0)
          (.leaf 1 1 10737 0)
          (.leaf 1 1 10697 0)
          (.leaf 1 1 10750 0))
         (.node
          (.leaf 0 1 9655 9400)
          (.leaf 0 1 9522 9000)
          (.leaf 0 1 9656 9400)
          (.leaf 0 1 9524 9000))
         (.leaf 1 1 10816 0)
         (.node
          (.leaf 0 1 9657 9400)
          (.leaf 0 1 9525 9000)
          (.leaf 0 1 9699 9500)
          (.leaf 0 1 9526 9000)))
        (.node
         (.leaf 0 1 9890 9600)
         (.leaf 0 1 9528 8600)
         (.leaf 0 1 9935 9700)
         (.leaf 0 1 9531 8600)))
       (.node
        (.node
         (.leaf 0 1 9295 7900)
         (.leaf 0 1 9155 7400)
         (.leaf 0 1 9301 7900)
         (.leaf 0 1 9198 7500))
        (.leaf 0 1 9423 7600)
        (.node
         (.leaf 0 1 9345 8000)
         (.leaf 0 1 9242 7600)
         (.leaf 0 1 9388 8100)
         (.leaf 0 1 9248 7600))
        (.leaf 0 1 9516 7800))
       (.node
        (.node
         (.leaf 1 1 10842 0)
         (.node
          (.leaf 0 1 9699 9500)
          (.leaf 0 1 9567 9100)
          (.leaf 0 1 9700 9500)
          (.leaf 0 1 9569 9100))
         (.leaf 1 1 10869 0)
         (.leaf 1 1 10976 0))
        (.node
         (.node
          (.leaf 0 1 9478 8800)
          (.leaf 0 1 9390 8500)
          (.leaf 0 1 9480 8800)
          (.leaf 0 1 9392 8500))
         (.leaf 0 1 9575 8700)
         (.node
          (.leaf 0 1 9481 8800)
          (.leaf 0 1 9394 8500)
          (.leaf 0 1 9483 8800)
          (.leaf 0 1 9434 8600))
         (.leaf 0 1 9578 8700))
        (.node
         (.leaf 1 1 10895 0)
         (.leaf 1 1 11003 0)
         (.leaf 1 1 10921 0)
         (.leaf 1 1 11029 0))
        (.node
         (.node
          (.leaf 0 1 9523 8900)
          (.leaf 0 1 9436 8600)
          (.leaf 0 1 9524 8900)
          (.leaf 0 1 9437 8600))
         (.leaf 0 1 9622 8800)
         (.leaf 1 1 11140 0)
         (.leaf 0 1 9665 8900)))
       (.node
        (.node
         (.leaf 0 1 9393 8100)
         (.leaf 0 1 9292 7700)
         (.leaf 0 1 9436 8200)
         (.leaf 0 1 9335 7800))
        (.leaf 0 1 9568 7900)
        (.node
         (.leaf 0 1 9480 8300)
         (.leaf 0 1 9341 7800)
         (.leaf 0 1 9484 8300)
         (.leaf 0 1 9384 7900))
        (.leaf 0 1 9660 8100))))
     (.node
      (.leaf 1 1 10318 0)
      (.leaf 1 1 10902 0)
      (.leaf 1 1 10526 0)
      (.leaf 1 1 11110 0))
     (.node
      (.node
       (.leaf 1 1 10781 0)
       (.leaf 1 1 11172 0)
       (.leaf 1 1 10885 0)
       (.leaf 1 1 11277 0))
      (.node
       (.node
        (.leaf 1 1 11163 0)
        (.node
         (.leaf 1 1 11166 0)
         (.leaf 0 1 9668 8900)
         (.leaf 1 1 11192 0)
         (.leaf 0 1 9711 9000))
        (.leaf 1 1 11215 0)
        (.node
         (.leaf 1 1 11218 0)
         (.leaf 0 1 9713 9000)
         (.leaf 1 1 11244 0)
         (.leaf 0 1 9756 9100)))
       (.node
        (.node
         (.leaf 0 1 9527 8400)
         (.leaf 0 1 9389 7900)
         (.leaf 0 1 9531 8400)
         (.leaf 0 1 9432 8000))
        (.leaf 0 1 9711 8200)
        (.node
         (.leaf 0 1 9574 8500)
         (.leaf 0 1 9475 8100)
         (.leaf 0 1 9578 8500)
         (.leaf 0 1 9480 8100))
        (.leaf 0 1 9802 8400))
       (.node
        (.leaf 1 1 11268 0)
        (.leaf 1 1 11494 0)
        (.leaf 1 1 11320 0)
        (.leaf 1 1 11546 0))
       (.node
        (.node
         (.leaf 0 1 9620 8600)
         (.leaf 0 1 9522 8200)
         (.leaf 0 1 9624 8600)
         (.leaf 0 1 9527 8200))
        (.leaf 0 1 9852 8500)
        (.node
         (.leaf 0 1 9666 8700)
         (.leaf 0 1 9569 8300)
         (.leaf 0 1 9669 8700)
         (.leaf 0 1 9573 8300))
        (.leaf 0 1 9943 8700)))
      (.leaf 1 1 11851 0)
      (.node
       (.leaf 1 1 11823 0)
       (.node
        (.leaf 1 1 11840 0)
        (.leaf 0 1 9992 8800)
        (.leaf 1 1 11892 0)
        (.leaf 0 1 10040 8900))
       (.leaf 1 1 11927 0)
       (.node
        (.leaf 1 1 11944 0)
        (.leaf 0 1 10088 9000)
        (.leaf 1 1 11996 0)
        (.leaf 0 1 10135 9100)))))
    (.node
     (.node
      (.node
       (.leaf 0 1 9674 7400)
       (.leaf 0 1 9030 5500)
       (.node
        (.leaf 0 1 9053 6500)
        (.leaf 0 1 8872 5800)
        (.leaf 0 1 9108 6600)
        (.leaf 0 1 8966 6000))
       (.leaf 0 1 9234 5900))
      (.leaf 0 1 9765 5700)
      (.node
       (.node
        (.leaf 0 1 9201 6800)
        (.leaf 0 1 9023 6100)
        (.leaf 0 1 9256 6900)
        (.leaf 0 1 9115 6300))
       (.leaf 0 1 9396 6200)
       (.node
        (.leaf 0 1 9348 7100)
        (.leaf 0 1 9171 6400)
        (.leaf 0 1 9401 7200)
        (.leaf 0 1 9226 6500))
       (.leaf 0 1 9600 6600))
      (.node
       (.leaf 0 1 9073 5000)
       (.leaf 0 1 8867 4100)
       (.leaf 0 1 9236 5300)
       (.leaf 0 1 9034 4400)))
     (.node
      (.leaf 0 1 8953 3300)
      (.leaf 0 1 8631 2000)
      (.leaf 0 1 9371 4000)
      (.leaf 0 1 9015 2600))
     (.node
      (.node
       (.node
        (.leaf 0 1 9454 7300)
        (.leaf 0 1 9317 6700)
        (.leaf 0 1 9544 7500)
        (.leaf 0 1 9371 6800))
       (.leaf 0 1 9760 6900)
       (.node
        (.leaf 0 1 9596 7600)
        (.leaf 0 1 9425 6900)
        (.leaf 0 1 9647 7700)
        (.leaf 0 1 9515 7100))
       (.leaf 0 1 9964 7300))
      (.node
       (.leaf 0 1 9399 5600)
       (.leaf 0 1 9199 4700)
       (.leaf 0 1 9560 5900)
       (.leaf 0 1 9364 5000))
      (.node
       (.node
        (.leaf 0 1 9737 7900)
        (.leaf 0 1 9568 7200)
        (.leaf 0 1 9787 8000)
        (.leaf 0 1 9619 7300))
       (.leaf 0 1 10169 7700)
       (.node
        (.leaf 0 1 9837 8100)
        (.leaf 0 1 9671 7400)
        (.leaf 0 1 9886 8200)
        (.leaf 0 1 9722 7500))
       (.leaf 0 1 10422 8200))
      (.node
       (.leaf 0 1 9720 6200)
       (.leaf 0 1 9527 5300)
       (.leaf 0 1 9879 6500)
       (.leaf 0 1 9651 5500)))
     (.node
      (.leaf 0 1 9791 4700)
      (.leaf 0 1 9358 3100)
      (.leaf 0 1 10263 5500)
      (.leaf 0 1 9737 3700)))
    (.node
     (.leaf 1 1 12395 0)
     (.node
      (.leaf 1 1 12059 0)
      (.node
       (.leaf 1 1 12031 0)
       (.node
        (.leaf 1 1 12048 0)
        (.leaf 0 1 10182 9200)
        (.leaf 1 1 12100 0)
        (.leaf 0 1 10229 9300))
       (.leaf 1 1 12135 0)
       (.leaf 1 1 12638 0))
      (.leaf 1 1 12267 0)
      (.node
       (.leaf 1 1 12240 0)
       (.leaf 1 1 12742 0)
       (.leaf 1 1 12344 0)
       (.leaf 1 1 12847 0)))
     (.node
      (.leaf 1 1 11151 0)
      (.leaf 1 1 11735 0)
      (.leaf 1 1 11360 0)
      (.leaf 1 1 11943 0))
     (.node
      (.leaf 1 1 12476 0)
      (.leaf 1 1 13431 0)
      (.leaf 1 1 12684 0)
      (.leaf 1 1 13639 0)))
    (.node
     (.node
      (.node
       (.node
        (.leaf 0 1 9934 8300)
        (.leaf 0 1 9772 7600)
        (.leaf 0 1 9983 8400)
        (.leaf 0 1 9822 7700))
       (.node
        (.leaf 0 1 9685 7100)
        (.leaf 0 0 6159 200)
        (.leaf 0 0 6317 700)
        (.leaf 0 0 6215 300))
       (.node
        (.leaf 0 1 10030 8500)
        (.leaf 0 1 9871 7800)
        (.leaf 0 1 10077 8600)
        (.leaf 0 1 9920 7900))
       (.node
        (.leaf 0 0 6372 800)
        (.leaf 0 0 6271 400)
        (.leaf 0 0 6427 900)
        (.leaf 0 0 6327 500)))
      (.node
       (.leaf 0 0 6243 0)
       (.leaf 0 1 9812 5800)
       (.leaf 0 0 6359 200)
       (.leaf 0 0 6336 0))
      (.node
       (.node
        (.leaf 0 1 10124 8700)
        (.leaf 0 1 9969 8000)
        (.leaf 0 1 10170 8800)
        (.leaf 0 0 6637 1500))
       (.node
        (.leaf 0 0 6483 1000)
        (.leaf 0 0 6382 600)
        (.leaf 0 0 6537 1100)
        (.leaf 0 0 6438 700))
       (.leaf 1 1 13423 0)
       (.node
        (.leaf 0 0 6592 1200)
        (.leaf 0 0 6493 800)
        (.leaf 0 0 6647 1300)
        (.leaf 0 0 6548 900)))
      (.node
       (.leaf 0 0 6442 300)
       (.leaf 0 0 6388 0)
       (.leaf 0 0 6556 500)
       (.leaf 0 0 6440 0)))
     (.node
      (.node
       (.leaf 0 1 9661 5000)
       (.leaf 0 1 9542 4300)
       (.leaf 0 0 6377 0)
       (.leaf 0 1 9673 4500))
      (.leaf 0 1 10118 4300)
      (.node
       (.leaf 0 0 6429 0)
       (.leaf 0 0 6473 0)
       (.leaf 0 0 6482 0)
       (.leaf 0 0 6525 0))
      (.leaf 0 1 10549 5000))
     (.node
      (.node
       (.leaf 1 1 13527 0)
       (.node
        (.leaf 0 0 6701 1400)
        (.leaf 0 0 6603 1000)
        (.leaf 0 0 6755 1500)
        (.leaf 0 0 6657 1100))
       (.leaf 1 1 13631 0)
       (.leaf 0 0 6992 1700))
      (.node
       (.leaf 0 0 6669 700)
       (.leaf 0 0 6523 100)
       (.leaf 0 0 6782 900)
       (.leaf 0 0 6637 300))
      (.node
       (.leaf 1 1 13735 0)
       (.leaf 0 0 7102 1900)
       (.leaf 1 1 13839 0)
       (.leaf 0 0 7212 2100))
      (.node
       (.leaf 0 0 6894 1100)
       (.leaf 0 0 6719 400)
       (.leaf 0 0 7005 1300)
       (.leaf 0 0 6832 600)))
     (.node
      (.leaf 0 0 6780 0)
      (.leaf 0 0 6863 0)
      (.leaf 0 0 6884 0)
      (.leaf 0 0 6968 0))))
   (.node
    (.node
     (.leaf 0 1 9325 1600)
     (.leaf 0 1 8888 0)
     (.leaf 0 1 10389 3100)
     (.leaf 0 1 9667 900))
    (.node
     (.leaf 0 1 9115 0)
     (.leaf 0 1 9380 0)
     (.leaf 0 1 9532 0)
     (.leaf 0 1 9797 0))
    (.node
     (.node
      (.leaf 0 1 9858 3100)
      (.leaf 0 1 9668 2100)
      (.leaf 0 1 10205 3600)
      (.leaf 0 1 10023 2600))
     (.leaf 0 1 10548 2000)
     (.node
      (.leaf 0 1 10597 4200)
      (.leaf 0 1 10378 3100)
      (.leaf 0 0 7057 0)
      (.leaf 0 0 7154 0))
     (.node
      (.leaf 0 1 10229 2200)
      (.leaf 0 1 10144 1500)
      (.leaf 0 1 10594 2700)
      (.leaf 0 1 10477 1900)))
    (.node
     (.leaf 0 1 10118 400)
     (.leaf 0 1 10213 0)
     (.leaf 0 1 11034 1500)
     (.leaf 0 1 10724 200)))
   (.node
    (.node
     (.node
      (.leaf 1 1 11568 0)
      (.leaf 1 1 12152 0)
      (.leaf 1 1 11978 300)
      (.leaf 1 1 12360 0))
     (.leaf 1 1 14919 0)
     (.node
      (.leaf 1 1 12891 1200)
      (.leaf 1 1 12568 0)
      (.node
       (.leaf 1 1 11871 800)
       (.leaf 1 1 11770 100)
       (.leaf 1 1 12085 1000)
       (.leaf 1 1 11986 300))
      (.leaf 1 1 12777 0))
     (.node
      (.leaf 1 1 13309 0)
      (.leaf 1 1 14264 0)
      (.leaf 1 1 13517 0)
      (.leaf 1 1 14472 0)))
    (.node
     (.node
      (.node
       (.leaf 1 1 13944 0)
       (.leaf 0 0 7321 2300)
       (.leaf 1 1 14048 0)
       (.leaf 0 0 7430 2500))
      (.leaf 0 0 7486 1700)
      (.leaf 1 1 15319 0)
      (.leaf 0 0 7721 2100))
     (.node
      (.leaf 0 0 7089 300)
      (.leaf 0 0 7072 0)
      (.leaf 0 0 7326 700)
      (.leaf 0 0 7176 0))
     (.node
      (.leaf 1 1 15527 0)
      (.leaf 0 0 7954 2500)
      (.leaf 1 1 15735 0)
      (.leaf 0 0 8186 2900))
     (.node
      (.leaf 0 0 7526 1000)
      (.leaf 0 0 7280 0)
      (.leaf 0 0 7724 1300)
      (.leaf 0 0 7450 200)))
    (.node
     (.node
      (.node
       (.leaf 1 0 8702 0)
       (.leaf 1 1 12270 600)
       (.leaf 1 0 8754 0)
       (.leaf 1 1 12499 800))
      (.node
       (.leaf 1 1 12203 0)
       (.leaf 1 1 12515 0)
       (.leaf 1 1 12436 200)
       (.leaf 1 1 12620 0))
      (.node
       (.leaf 1 0 8806 0)
       (.leaf 1 0 9058 0)
       (.leaf 1 0 8858 0)
       (.leaf 1 0 9111 0))
      (.node
       (.leaf 1 1 12674 400)
       (.leaf 1 1 12724 0)
       (.leaf 1 1 13075 800)
       (.leaf 1 1 12902 100)))
     (.node
      (.leaf 1 1 13726 0)
      (.leaf 1 1 14681 0)
      (.node
       (.leaf 1 1 13072 0)
       (.leaf 1 1 13464 0)
       (.leaf 1 1 13177 0)
       (.leaf 1 1 13568 0))
      (.leaf 1 1 14889 0))
     (.node
      (.node
       (.leaf 1 0 8910 0)
       (.leaf 1 0 9163 0)
       (.leaf 1 0 8962 0)
       (.leaf 1 0 9215 0))
      (.node
       (.leaf 1 1 13705 1400)
       (.leaf 1 1 13242 400)
       (.leaf 1 0 9495 0)
       (.node
        (.leaf 1 0 9452 0)
        (.leaf 1 1 12885 100)
        (.leaf 1 0 9478 0)
        (.leaf 1 1 13007 200)))
      (.node
       (.leaf 1 0 9014 0)
       (.leaf 1 0 9267 0)
       (.leaf 1 0 9066 0)
       (.leaf 1 0 9319 0))
      (.node
       (.leaf 1 0 9547 0)
       (.node
        (.leaf 1 0 9504 0)
        (.leaf 1 0 9664 0)
        (.leaf 1 0 9530 0)
        (.leaf 1 0 9691 0))
       (.leaf 1 0 9599 0)
       (.node
        (.leaf 1 0 9556 0)
        (.leaf 1 0 9717 0)
        (.leaf 1 0 9582 0)
        (.leaf 1 0 9743 0))))
     (.node
      (.node
       (.leaf 1 1 13281 0)
       (.leaf 1 1 13672 0)
       (.leaf 1 1 13563 200)
       (.leaf 1 1 13777 0))
      (.node
       (.leaf 1 1 14115 0)
       (.leaf 1 1 14617 0)
       (.leaf 1 1 14219 0)
       (.leaf 1 1 14722 0))
      (.node
       (.node
        (.leaf 1 1 13164 100)
        (.leaf 1 1 13268 0)
        (.leaf 1 1 13294 200)
        (.leaf 1 1 13320 0))
       (.leaf 1 1 13881 0)
       (.node
        (.leaf 1 1 13510 400)
        (.leaf 1 1 13454 100)
        (.leaf 1 0 9912 0)
        (.leaf 1 1 13680 300))
       (.node
        (.leaf 1 1 13562 0)
        (.leaf 1 1 13763 0)
        (.leaf 1 1 13614 0)
        (.leaf 1 1 13815 0)))
      (.node
       (.leaf 1 1 14323 0)
       (.leaf 1 1 14826 0)
       (.node
        (.leaf 1 1 13976 0)
        (.leaf 1 1 14203 0)
        (.leaf 1 1 14028 0)
        (.leaf 1 1 14255 0))
       (.leaf 1 1 14930 0))))
    (.node
     (.node
      (.leaf 1 1 15944 0)
      (.leaf 0 0 8458 3400)
      (.node
       (.leaf 0 0 8769 5600)
       (.leaf 0 0 8348 4200)
       (.leaf 0 0 8873 5800)
       (.leaf 0 0 8452 4400))
      (.leaf 0 0 8690 3800))
     (.node
      (.leaf 0 0 7956 1700)
      (.leaf 0 0 7651 500)
      (.leaf 0 0 8151 2000)
      (.leaf 0 0 7850 800))
     (.node
      (.node
       (.leaf 0 0 9019 6100)
       (.leaf 0 0 8555 4600)
       (.leaf 0 0 9123 6300)
       (.leaf 0 0 8658 4800))
      (.leaf 0 0 8922 4200)
      (.node
       (.leaf 0 0 9227 6500)
       (.leaf 0 0 8761 5000)
       (.leaf 0 0 9374 6800)
       (.leaf 0 0 8825 5100))
      (.leaf 0 0 9199 4700))
     (.node
      (.leaf 0 0 8344 2300)
      (.leaf 0 0 8047 1100)
      (.leaf 0 0 8573 2700)
      (.leaf 0 0 8243 1400))))
   (.node
    (.node
     (.node
      (.leaf 0 0 7162 0)
      (.leaf 0 0 7258 0)
      (.leaf 0 0 7266 0)
      (.leaf 0 0 7362 0))
     (.node
      (.leaf 0 0 7361 0)
      (.leaf 0 0 7471 0)
      (.leaf 0 0 7465 0)
      (.leaf 0 0 7576 0))
     (.leaf 0 0 7861 0)
     (.leaf 0 0 8054 0))
    (.node
     (.node
      (.leaf 0 1 10770 1700)
      (.leaf 0 1 10711 1100)
      (.leaf 0 0 7693 0)
      (.leaf 0 1 11111 1600))
     (.leaf 0 1 11647 1200)
     (.node
      (.leaf 0 0 7797 0)
      (.leaf 0 0 7922 0)
      (.leaf 0 0 7901 0)
      (.leaf 0 0 8027 0))
     (.node
      (.leaf 0 0 8056 0)
      (.leaf 0 1 11381 900)
      (.leaf 0 0 8160 0)
      (.leaf 0 0 8302 0)))
    (.node
     (.leaf 0 0 8070 0)
     (.leaf 0 0 8263 0)
     (.leaf 0 0 8436 400)
     (.leaf 0 0 8471 0))
    (.node
     (.leaf 0 0 8490 0)
     (.node
      (.leaf 0 0 8264 0)
      (.leaf 0 0 8406 0)
      (.leaf 0 0 8368 0)
      (.leaf 0 0 8510 0))
     (.leaf 0 0 8699 0)
     (.leaf 0 0 8963 0))))

set_option maxRecDepth 100000 in
/-- The kernel replays the tree with δ = 10⁻⁵, C = 137/125, Λ = 10⁷ and G = 16. -/
theorem tree_ok : check (1/100000) (137/125) 10000000 16 tree (3/10) (9/10) (1/2) 1 = true := by
  decide +kernel
end CC2.Direct.OctetCert
