-- base definition used across interactive theorems
def add : Nat -> Nat -> Nat =
  \m n. natElim (\k. Nat) n (\k rec. succ rec) m

-- completed tactic-generated proofs (verified by kernel)
theorem eq_symm : (A : Type) -> (x y : A) -> Eq A x y -> Eq A y x =
  \A. \x. \y. \p. J A (\a. \b. \q. Eq A y b -> Eq A y a) (\a. \h. h) x y p refl

theorem add_zero_right : forall (n : Nat), Eq Nat (add n 0) n =
  \n. natElim (\k. Eq Nat (natElim (\k1. Nat) 0 (\k1. \rec. succ rec) k) k) refl (\k. \ih. J Nat (\a. \b. \q. Eq Nat (succ b) (succ k) -> Eq Nat (succ a) (succ k)) (\a. \h. h) (natElim (\k1. Nat) 0 (\k1. \rec. succ rec) k) k ih refl) n

theorem add_succ_right : forall (n m : Nat), Eq Nat (add n (succ m)) (succ (add n m)) =
  \n. \m. natElim (\k. Eq Nat (natElim (\k1. Nat) (succ m) (\k1. \rec. succ rec) k) (succ (natElim (\k1. Nat) m (\k1. \rec. succ rec) k))) refl (\k. \ih. J Nat (\a. \b. \q. Eq Nat (succ b) (succ (succ (natElim (\k1. Nat) m (\k1. \rec. succ rec) k))) -> Eq Nat (succ a) (succ (succ (natElim (\k1. Nat) m (\k1. \rec. succ rec) k)))) (\a. \h. h) (natElim (\k1. Nat) (succ m) (\k1. \rec. succ rec) k) (succ (natElim (\k1. Nat) m (\k1. \rec. succ rec) k)) ih refl) n

theorem add_comm : forall (n m : Nat), Eq Nat (add n m) (add m n) =
  \n. \m. natElim (\k. Eq Nat (natElim (\k1. Nat) m (\k1. \rec. succ rec) k) (natElim (\k1. Nat) k (\k1. \rec. succ rec) m)) (eq_symm Nat (natElim (\k1. Nat) 0 (\k1. \rec. succ rec) m) m (add_zero_right m)) (\k. \ih. J Nat (\a. \b. \q. Eq Nat (succ b) (natElim (\k1. Nat) (succ k) (\k1. \rec. succ rec) m) -> Eq Nat (succ a) (natElim (\k1. Nat) (succ k) (\k1. \rec. succ rec) m)) (\a. \h. h) (natElim (\k1. Nat) m (\k1. \rec. succ rec) k) (natElim (\k1. Nat) k (\k1. \rec. succ rec) m) ih (J Nat (\a. \b. \q. Eq Nat a (natElim (\k1. Nat) (succ k) (\k1. \rec. succ rec) m) -> Eq Nat b (natElim (\k1. Nat) (succ k) (\k1. \rec. succ rec) m)) (\a. \h. h) (natElim (\k1. Nat) (succ k) (\k1. \rec. succ rec) m) (succ (natElim (\k1. Nat) k (\k1. \rec. succ rec) m)) (add_succ_right m k) refl)) n

-- skeleton theorems with typed holes ready for `curry-howard tui examples/interactive.ch`
theorem try_eq_symm : (A : Type) -> (x y : A) -> Eq A x y -> Eq A y x = ?

theorem try_pair_swap : (A B : Type) -> A * B -> B * A = ?

theorem try_either_comm : (A B : Type) -> Either A B -> Either B A = ?

theorem try_add_zero_right : forall (n : Nat), Eq Nat (add n 0) n = ?

theorem try_add_succ_right : forall (n m : Nat), Eq Nat (add n (succ m)) (succ (add n m)) = ?

theorem try_add_comm : forall (n m : Nat), Eq Nat (add n m) (add m n) = ?
