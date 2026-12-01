-- polymorphic identity and composition
def id : (A : Type) -> A -> A =
  \A x. x

def compose : (A B C : Type) -> (B -> C) -> (A -> B) -> A -> C =
  \A B C g f x. g (f x)

-- arithmetic via natElim
def add : Nat -> Nat -> Nat =
  \m n. natElim (\k. Nat) n (\k rec. succ rec) m

def mul : Nat -> Nat -> Nat =
  \m n. natElim (\k. Nat) 0 (\k rec. add n rec) m

theorem two_plus_two : Eq Nat (add 2 2) 4 =
  refl

theorem two_times_three : Eq Nat (mul 2 3) 6 =
  refl

-- equational reasoning via J
theorem sym : (A : Type) -> (x y : A) -> Eq A x y -> Eq A y x =
  \A x y p. J A (\a b q. Eq A b a) (\a. refl) x y p

theorem trans : (A : Type) -> (x y z : A) -> Eq A x y -> Eq A y z -> Eq A x z =
  \A x y z p q. J A (\a b r. Eq A b z -> Eq A a z) (\a h. h) x y p q

theorem cong : (A B : Type) -> (f : A -> B) -> (x y : A) -> Eq A x y -> Eq B (f x) (f y) =
  \A B f x y p. J A (\a b q. Eq B (f a) (f b)) (\a. refl) x y p

theorem subst : (A : Type) -> (P : A -> Type) -> (x y : A) -> Eq A x y -> P x -> P y =
  \A P x y p px. J A (\a b q. P a -> P b) (\a h. h) x y p px

-- structural induction proofs
theorem add_zero_left : forall (n : Nat), Eq Nat (add zero n) n =
  \n. refl

theorem add_zero_right : forall (n : Nat), Eq Nat (add n zero) n =
  \n. natElim (\k. Eq Nat (add k zero) k) refl (\k ih. cong Nat Nat (\x. succ x) (add k zero) k ih) n

-- dependent pairs and sums
theorem dep_pair_ex : (n : Nat) * Eq Nat (add n zero) n =
  (2, refl)

def either_swap : (A B : Type) -> Either A B -> Either B A =
  \A B s. case s of
    | inl a => inr a
    | inr b => inl b
