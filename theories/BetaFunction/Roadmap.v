(** * Roadmap: the beta-function development over a type isomorphic to ℕ.

    A meta-level blueprint that the object-level PA development in this
    directory (Basics, Division, Coprime, Sets, Beta, Cantor,
    BetaTheorems) follows statement-for-statement.  It proves the same
    results — Euclidean division, coprimality, the Chinese Remainder
    Theorem, Gödel's β-function, the Cantor pairing, and the diagonal
    theorem — but in Rocq's own logic over the inductive type [net]
    (a private copy of the naturals), rather than as object-level
    deductions [BF ⊢ φ] in first-order PA.

    It is fully self-contained (no imports) and is included only as a
    readable reference for the object-level files. *)

Inductive net : Type :=
|  O : net
|  S : net -> net.

Fixpoint add x y : net :=
  match x with
  | O => y 
  | S x => S (add x y)
  end.
Notation "x + y" := (add x y).

Fixpoint mul x y : net :=
  match x with
  | O => O 
  | S x => y + mul x y
  end.
Notation "x * y" := (mul x y).

(* Basic properties *)
Lemma net_S_O x : S x <> O.
Proof. intros H; inversion H. Qed.

Lemma add_O_r x : x + O = x.
Proof. induction x; simpl; congruence. Qed.

Lemma add_S_r x y : x + S y = S (x + y).
Proof. induction x; simpl; congruence. Qed.

Lemma add_O_l x : O + x = x.
Proof. reflexivity. Qed.

Lemma add_S_l x y : S x + y = S (x + y).
Proof. reflexivity. Qed.

Lemma add_assoc x y z : (x + y) + z = x + (y + z).
Proof. induction x; simpl; congruence. Qed.

Lemma add_comm x y : x + y = y + x.
Proof.
  induction x; simpl.
  - symmetry; exact (add_O_r y).
  - now rewrite add_S_r, IHx.
Qed.

Lemma mul_O_l x : O * x = O.
Proof. reflexivity. Qed.

Lemma mul_S_l x y : S x * y = y + x * y.
Proof. reflexivity. Qed.

Lemma mul_O_r x : x * O = O.
Proof. 
  induction x; simpl.
  - reflexivity. 
  - exact IHx. 
Qed.

Lemma mul_S_r x y : x * S y = x + x * y.
Proof. 
  induction x; simpl.
  { reflexivity. }
  now rewrite IHx, <-!add_assoc, (add_comm y x). 
Qed.

Lemma mul_add_distr_l x y z :
  x * (y + z) = x * y + x * z.
Proof.
  induction x; simpl.
  { reflexivity. }
  rewrite IHx, ->!add_assoc. 
  rewrite <-(add_assoc z), (add_comm z).
  now rewrite !add_assoc.
Qed.

Lemma mul_add_distr_r x y z : 
  (x + y) * z = x * z + y * z.
Proof.
  induction x; simpl.
  { reflexivity. }
  now rewrite IHx, <-!add_assoc.
Qed.

Lemma mul_assoc x y z : 
  (x * y) * z = x * (y * z).
Proof.
  induction x; simpl.
  { reflexivity. }
  now rewrite mul_add_distr_r, IHx.
Qed.

Lemma mul_comm x y : 
  x * y = y * x.
Proof.
  induction x; simpl.
  { now rewrite mul_O_r. }
  now rewrite IHx, mul_S_r.
Qed.

Lemma eq_dec (x y : net) : {x = y} + {x <> y}.
Proof.
  revert y.
  induction x as [|x IH]; intros [|y].
  - left; reflexivity.
  - right; congruence.
  - right; congruence.
  - destruct (IH y) as [|].
    + left; f_equal; auto.
    + right; congruence.
Defined.


Definition net_lt x y := exists k, x + S k = y.
Notation "x < y"  := (net_lt x y).
Definition net_le x y := exists k, x + k = y.
Notation "x <= y" := (net_le x y).

Notation "0" := O.
Notation "1" := (S O).
Notation "2" := (S (S O)).
Notation "x > y" := (net_lt y x) (at level 70, only parsing).

Notation "x < y < z"   := (net_lt x y /\ net_lt y z) (at level 70, y at next level).
Notation "x < y <= z"  := (net_lt x y /\ net_le y z) (at level 70, y at next level).
Notation "x <= y < z"  := (net_le x y /\ net_lt y z) (at level 70, y at next level).
Notation "x <= y <= z" := (net_le x y /\ net_le y z) (at level 70, y at next level).

(*--------------------------------------------------------------------
                        Order helper lemmas
--------------------------------------------------------------------*)

Lemma add_cancel_l k m n :
  k + m = k + n -> m = n.
Proof.
  induction k as [|k IH].
  - rewrite !add_O_l. auto.
  - rewrite !add_S_l. intros H. apply IH. congruence.
Qed.

Lemma add_cancel_r k m n :
  m + k = n + k -> m = n.
Proof.
  intros H. apply (add_cancel_l k).
  rewrite (add_comm k m), (add_comm k n). exact H.
Qed.

Lemma lt_le x y : x < y -> x <= y.
Proof. intros [k Hk]. exists (S k). exact Hk. Qed.

Lemma le_refl x : x <= x.
Proof. exists 0. apply add_O_r. Qed.

Lemma pos_S x : 0 < S x.
Proof. exists x. apply add_O_l. Qed.

Lemma lt_S_diag x : x < S x.
Proof. exists 0. rewrite add_S_r, add_O_r. reflexivity. Qed.

Lemma le_trans x y z : x <= y -> y <= z -> x <= z.
Proof. intros [k Hk] [l Hl]. exists (k + l). rewrite <- add_assoc, Hk. exact Hl. Qed.

Lemma lt_S_mono x y : x < y -> S x < S y.
Proof. intros [k Hk]. exists k. rewrite add_S_l. f_equal. exact Hk. Qed.

Lemma trichotomy x y : x < y \/ x = y \/ y < x.
Proof.
  revert y. induction x as [|x IH]; intros y.
  - destruct y as [|y].
    + right; left; reflexivity.
    + left. apply pos_S.
  - destruct y as [|y].
    + right; right. apply pos_S.
    + destruct (IH y) as [H|[H|H]].
      * left. apply lt_S_mono. exact H.
      * right; left. f_equal. exact H.
      * right; right. apply lt_S_mono. exact H.
Qed.

Lemma lt_irrefl x : ~ x < x.
Proof.
  intros [k Hk].
  assert (x + S k = x + O) as H by (rewrite add_O_r; exact Hk).
  apply add_cancel_l in H. apply (net_S_O k). exact H.
Qed.

Lemma le_lt_absurd x y : y <= x -> x < y -> False.
Proof.
  intros [p Hp] [j Hj].
  rewrite <- Hp, add_assoc in Hj.
  assert (p + S j = O) as H.
  { apply (add_cancel_l y). rewrite add_O_r. exact Hj. }
  rewrite add_S_r in H. apply (net_S_O (p + j)). exact H.
Qed.

Lemma le_add_r x y : x <= x + y.
Proof. exists y. reflexivity. Qed.

Lemma le_add_l x y : y <= x + y.
Proof. exists x. apply add_comm. Qed.

Lemma lt_le_trans x y z : x < y -> y <= z -> x < z.
Proof.
  intros [k Hk] [l Hl]. exists (k + l).
  rewrite <- add_S_l, <- add_assoc, Hk. exact Hl.
Qed.

Lemma le_lt_trans x y z : x <= y -> y < z -> x < z.
Proof.
  intros [k Hk] [l Hl]. exists (k + l).
  rewrite <- add_S_r, <- add_assoc, Hk. exact Hl.
Qed.

Lemma le_mul_r x n : 0 < n -> x <= x * n.
Proof.
  intros [m Hm]. rewrite add_O_l in Hm. rewrite <- Hm.
  rewrite mul_S_r. apply le_add_r.
Qed.

Lemma mul_1_l x : 1 * x = x.
Proof. rewrite mul_S_l, mul_O_l, add_O_r. reflexivity. Qed.

Lemma le_mul_l x n : 0 < n -> x <= n * x.
Proof. intros H. rewrite mul_comm. apply le_mul_r. exact H. Qed.

Lemma mul_1_r x : x * 1 = x.
Proof. rewrite mul_S_r, mul_O_r, add_O_r. reflexivity. Qed.

Lemma mul4 b c x y : (b * c) * (x * y) = (b * x) * (c * y).
Proof.
  rewrite (mul_assoc b c (x * y)), (mul_assoc b x (c * y)).
  f_equal.
  rewrite <- mul_assoc, (mul_comm c x), mul_assoc. reflexivity.
Qed.

Lemma lt_S_le x y : x < S y -> x <= y.
Proof. intros [k Hk]. rewrite add_S_r in Hk. exists k. congruence. Qed.

Lemma mul_pos a b : 0 < a -> 0 < b -> 0 < a * b.
Proof.
  intros [a' Ha] [b' Hb]. rewrite add_O_l in Ha, Hb. rewrite <- Ha, <- Hb.
  exists (b' + a' * S b'). rewrite add_O_l, mul_S_l, add_S_l. reflexivity.
Qed.

Lemma pos_add_1 x : 0 < x + 1.
Proof. exists x. rewrite add_O_l, add_S_r, add_O_r. reflexivity. Qed.

Lemma add_eq_O x y : x + y = 0 -> x = 0 /\ y = 0.
Proof.
  intros H. destruct x as [|x].
  - rewrite add_O_l in H. split; [reflexivity | exact H].
  - rewrite add_S_l in H. exfalso. apply (net_S_O (x + y)). exact H.
Qed.

Lemma mul_eq_O x y : x * y = 0 -> x = 0 \/ y = 0.
Proof.
  intros H. destruct x as [|x].
  - left. reflexivity.
  - destruct y as [|y].
    + right. reflexivity.
    + exfalso. rewrite mul_S_l, add_S_l in H. apply (net_S_O (y + x * S y)). exact H.
Qed.

Lemma mul_2_l x : 2 * x = x + x.
Proof. rewrite mul_S_l, mul_S_l, mul_O_l, add_O_r. reflexivity. Qed.

Lemma mul_2_S x : 2 * S x = 2 * x + 2.
Proof. rewrite mul_S_r. apply add_comm. Qed.

Lemma mul_S_SS y : S y * S (S y) = y * S y + 2 * y + 2.
Proof.
  rewrite (mul_S_l y (S (S y))), (mul_S_r y (S y)), (mul_2_l y).
  assert (H2y : 2 + y = S (S y)) by reflexivity.
  rewrite <- H2y.
  rewrite <- (add_assoc (y * S y) y y).
  rewrite (add_comm 2 y).
  rewrite (add_comm y (y * S y)).
  rewrite (add_comm (y + 2) (y * S y + y)).
  rewrite <- (add_assoc (y * S y + y) y 2).
  reflexivity.
Qed.

Lemma add_self_inj a b : a + a = b + b -> a = b.
Proof.
  revert b. induction a as [|a IH]; intros b H.
  - rewrite add_O_l in H. symmetry in H. apply add_eq_O in H as [-> _]. reflexivity.
  - destruct b as [|b].
    + rewrite add_O_l, add_S_l in H. exfalso. apply (net_S_O (a + S a)). exact H.
    + f_equal. apply IH. rewrite !add_S_l, !add_S_r in H. congruence.
Qed.

Lemma mul_2_inj a b : 2 * a = 2 * b -> a = b.
Proof. rewrite !mul_2_l. apply add_self_inj. Qed.

Lemma neq_O_pos x : x <> 0 -> 0 < x.
Proof.
  destruct x as [|x].
  - intros H. exfalso. apply H. reflexivity.
  - intros _. apply pos_S.
Qed.

Lemma add_shuffle a b c d : a + b + c + d = (a + c) + (b + d).
Proof.
  rewrite (add_assoc a b c), (add_assoc a (b + c) d).
  rewrite (add_assoc a c (b + d)).
  f_equal.
  rewrite (add_assoc b c d).
  rewrite (add_comm b (c + d)), (add_assoc c d b).
  f_equal. apply add_comm.
Qed.

Lemma nlt_O x : ~ x < 0.
Proof. intros [k Hk]. rewrite add_S_r in Hk. apply (net_S_O (x + k)). exact Hk. Qed.

Lemma lt_trans x y z : x < y -> y < z -> x < z.
Proof. intros H1 H2. apply (lt_le_trans _ y). exact H1. apply lt_le. exact H2. Qed.

Lemma lt_le_S x y : x < y -> S x <= y.
Proof. intros [q Hq]. exists q. rewrite add_S_l, <- add_S_r. exact Hq. Qed.

Lemma lt_of_S_le x y : S x <= y -> x < y.
Proof. intros [q Hq]. exists q. rewrite add_S_r, <- add_S_l. exact Hq. Qed.

Lemma le_S_l x y : S x <= y -> x <= y.
Proof. intros H. apply lt_le. apply lt_of_S_le. exact H. Qed.

Lemma le_lt_S x y : x <= y -> x < S y.
Proof. intros [k Hk]. exists k. rewrite add_S_r, Hk. reflexivity. Qed.

(*--------------------------------------------------------------------
                        Euclidean Division
--------------------------------------------------------------------*)

Fact lt_S_split x y :
  x < S y -> x = y \/ x < y.
Proof.
  intros [k Hk]. rewrite add_S_r in Hk.
  assert (x + k = y) as H by congruence.
  destruct k as [|k].
  - left. rewrite add_O_r in H. exact H.
  - right. exists k. exact H.
Qed.

Definition Euclid d x :
  exists q r, x = q*d + r /\ (O < d <-> r < d).
Proof.
  destruct d as [|d].
  exists O, x.
  { repeat split.
    - intros [k Hk]. apply net_S_O in Hk as [].
    - intros [k Hk]. exists (x + k).
      now rewrite add_S_r in Hk.
  }
  induction x as [|x IH].
  - exists O, O. cbn. now repeat split.
  - destruct IH as (q&r&[]).
    destruct (eq_dec r d).
    + exists (S q), O. repeat split; auto. 
      rewrite add_O_r, mul_S_l, add_S_l.
      f_equal. rewrite add_comm, H, e. reflexivity.
    + exists q, (S r).
      split.
      * rewrite add_S_r. f_equal. exact H.
      * split.
        -- intros _.
           assert (r < S d) as Hr by (apply H0; apply pos_S).
           apply lt_S_split in Hr as [->|Hr].
           ++ congruence.
           ++ destruct Hr as [k Hk]. exists k. rewrite add_S_l. f_equal. exact Hk.
        -- intros _. apply pos_S.
Qed.

Lemma Archemedian x d :
  exists q, x < S q * S d.
Proof.
  destruct (Euclid (S d) x) as (q&r&E&H).
  exists q.
  assert (r < S d) as [k Hk] by (apply H; apply pos_S).
  exists k. rewrite E, add_assoc, Hk. rewrite (add_comm (q * S d) (S d)).
  symmetry. apply mul_S_l.
Qed.

Lemma Euclid_unique d q1 r1 q2 r2 :
  r1 < d -> r2 < d ->
  q1*d + r1 = q2*d + r2 -> q1 = q2 /\ r1 = r2.
Proof.
  intros H1 H2 E.
  destruct (trichotomy q1 q2) as [Hlt|[Heq|Hgt]].
  - exfalso.
    destruct Hlt as [k Hk].
    rewrite <- Hk, mul_add_distr_r, add_assoc in E.
    apply add_cancel_l in E.
    rewrite mul_S_l, add_assoc in E.
    apply (le_lt_absurd r1 d).
    + exists (k * d + r2). symmetry. exact E.
    + exact H1.
  - subst q2. split.
    + reflexivity.
    + apply add_cancel_l in E. exact E.
  - exfalso.
    destruct Hgt as [k Hk].
    rewrite <- Hk, mul_add_distr_r, add_assoc in E.
    apply add_cancel_l in E.
    rewrite mul_S_l, add_assoc in E.
    apply (le_lt_absurd r2 d).
    + exists (k * d + r1). exact E.
    + exact H2.
Qed.

Definition divides x a := exists k, a = x * k.
Notation "x <d a" := (divides x a) (at level 70). 

Fact divides_leq x y :
 0 < y -> x <d y -> x <= y.
Proof.
  intros Hy [k Hk]. destruct k as [|k].
  - exfalso. rewrite mul_O_r in Hk. subst y. apply (lt_irrefl O). exact Hy.
  - exists (x * k). rewrite mul_S_r in Hk. symmetry. exact Hk.
Qed.

Fact divides_transitivity b {a c} :
  a <d b -> b <d c -> a <d c.
Proof. intros [k Hk] [l Hl]. exists (k*l). rewrite Hl, Hk, mul_assoc. reflexivity. Qed.

Fact divides_refl x : x <d x.
Proof. exists 1. symmetry. apply mul_1_r. Qed.

(*--------------------------------------------------------------------
                          Coprime Numbers                             
--------------------------------------------------------------------*)

Definition coprime n1 n2 :=
  n2 > 0 /\ exists x1 x2, n1*x1 = n2*x2 + 1.
Notation "n1 ⊥ n2" := (coprime n1 n2) (at level 70).

Fact coprime_symmetry n1 n2 :
  n1 ⊥ n2 -> n2 ⊥ n1.
Proof.
  intros (N2 & x1 & x2 & H).
  assert (n1 > 0) as N1.
  { destruct n1 as [|n1'].
    - exfalso. rewrite mul_O_l, add_S_r, add_O_r in H.
      symmetry in H. apply (net_S_O (n2 * x2)). exact H.
    - apply pos_S. }
  assert (x2 < S (x1 + x2) * n1) as B1.
  { apply (le_lt_trans _ (x1 + x2)).
    - apply le_add_l.
    - apply (lt_le_trans _ (S (x1 + x2))).
      + apply lt_S_diag.
      + apply le_mul_r. exact N1. }
  assert (x1 < S (x1 + x2) * n2) as B2.
  { apply (le_lt_trans _ (x1 + x2)).
    - apply le_add_r.
    - apply (lt_le_trans _ (S (x1 + x2))).
      + apply lt_S_diag.
      + apply le_mul_r. exact N2. }
  destruct B1 as [k1 Hk1]. destruct B2 as [k2 Hk2].
  split; [exact N1|].
  exists (S k1), (S k2).
  assert (n2 * S k1 + n2 * x2 = n1 * S k2 + n1 * x1) as Key.
  { rewrite <- mul_add_distr_l, <- mul_add_distr_l.
    rewrite (add_comm (S k1) x2), (add_comm (S k2) x1).
    rewrite Hk1, Hk2.
    rewrite (mul_comm n2 (S (x1 + x2) * n1)), (mul_comm n1 (S (x1 + x2) * n2)).
    rewrite mul_assoc, mul_assoc.
    rewrite (mul_comm n2 n1). reflexivity. }
  apply (add_cancel_r (n2 * x2)).
  rewrite Key, H, add_assoc.
  f_equal. apply add_comm.
Qed.

Fact coprime_1 n :
  n > 0 -> 1 ⊥ n.
Proof.
  intros H. split; [exact H|]. exists 1, 0. rewrite mul_O_r, add_O_l. reflexivity.
Qed.

Lemma coprime_product a b c :
  a ⊥ b -> a ⊥ c -> a ⊥ (b*c).
Proof.
  intros Hb%coprime_symmetry Hc%coprime_symmetry.
  destruct Hb as (Pb & x1 & y1 & H1).
  destruct Hc as (Pc & x2 & y2 & H2).
  apply coprime_symmetry.
  split; [exact Pb|].
  exists (x1 * x2), (a * y1 * y2 + y1 + y2).
  rewrite mul4, H1, H2.
  rewrite mul_add_distr_r, mul_1_l.
  rewrite mul_add_distr_l, mul_1_r.
  rewrite mul_add_distr_l, mul_add_distr_l.
  rewrite (mul_assoc a y1 y2).
  rewrite <- (mul_assoc a a (y1 * y2)).
  rewrite (mul4 a a y1 y2).
  rewrite (add_assoc (a * y1 * (a * y2) + a * y1) (a * y2) 1).
  reflexivity.
Qed.

(*--------------------------------------------------------------------
                          Coding Finite Sets                          
--------------------------------------------------------------------*)
Definition In    i s N := (N*S i + 1) <d s.
Definition notIn i s N := (N*S i + 1) ⊥  s.
Notation "x ∈ ( s ; N )" :=    (In x s N) (at level 70).
Notation "x ∉ ( s ; N )" := (notIn x s N) (at level 70).

Definition all_divisors n N :=N > 0 /\ forall i, 0 < i <= n -> i <d N.
Notation δ := all_divisors.

Lemma exists_all_divisors n :
  exists N, δ n N.
Proof.
  unfold all_divisors. induction n as [|n (N&H1&H2)].
  - exists 1. split.
    + apply pos_S.
    + intros i [Hlt Hle]. exfalso. apply (lt_irrefl O). apply (lt_le_trans O i O); assumption.
  - exists (N * S n). split.
    + apply mul_pos; [exact H1 | apply pos_S].
    + intros i [Hlt Hle].
      destruct Hle as [k Hk]. destruct k as [|k].
      * rewrite add_O_r in Hk. subst i.
        exists N. apply mul_comm.
      * assert (0 < i <= n) as H.
        { split; [exact Hlt|]. apply lt_S_le. exists k. exact Hk. }
        apply H2 in H as [m Hm].
        exists (m * S n). rewrite Hm, mul_assoc. reflexivity.
Qed.

Lemma coprime_neighbour i k N :
  k <d N -> (N*i + 1) ⊥ (N*(i + k) + 1).
Proof.
  intros [N' HN'].
  destruct (eq_dec (N * i) O) as [E|E].
  - rewrite E, add_O_l. apply coprime_1. apply pos_add_1.
  - apply coprime_symmetry. split; [apply pos_add_1|].
    assert (0 < i) as Hi.
    { apply neq_O_pos. intros Ei. apply E. rewrite Ei, mul_O_r. reflexivity. }
    assert (0 < N') as HN'p.
    { apply neq_O_pos. intros EN'. apply E. rewrite HN', EN', mul_O_r, mul_O_l. reflexivity. }
    assert (0 < i * (i + k) * N') as Hpos.
    { apply mul_pos; [apply mul_pos; [exact Hi|] | exact HN'p].
      apply (lt_le_trans _ i); [exact Hi | apply le_add_r]. }
    destruct Hpos as [x2 Hx2]. rewrite add_O_l in Hx2.
    exists (i * i * N'), x2.
    apply (add_cancel_r (N * i)).
    assert ((N*(i+k)+1)*(i*i*N') + N*i = (N*i+1)*(i*(i+k)*N')) as KEY.
    { assert (N*i = i*k*N') as eqD.
      { rewrite HN', mul_comm, mul_assoc. reflexivity. }
      assert (N*k*(i*i*N') = N*i*(i*k*N')) as eqB.
      { rewrite (mul_assoc N k (i*i*N')), (mul_assoc N i (i*k*N')).
        f_equal.
        rewrite <- (mul_assoc k (i*i) N'), <- (mul_assoc i (i*k) N').
        f_equal.
        rewrite (mul_comm k (i*i)), mul_assoc. reflexivity. }
      rewrite (mul_add_distr_l i i k), (mul_add_distr_r (i*i) (i*k) N').
      rewrite (mul_add_distr_l N i k).
      rewrite (mul_add_distr_r (N*i + N*k) 1 (i*i*N')).
      rewrite (mul_add_distr_r (N*i) (N*k) (i*i*N')).
      rewrite (mul_add_distr_l (N*i+1) (i*i*N') (i*k*N')).
      rewrite (mul_add_distr_r (N*i) 1 (i*i*N')).
      rewrite (mul_add_distr_r (N*i) 1 (i*k*N')).
      rewrite !mul_1_l.
      rewrite add_shuffle.
      f_equal.
      rewrite eqB. f_equal. exact eqD. }
    rewrite KEY, <- Hx2, mul_S_r.
    rewrite (add_assoc ((N*i+1)*x2) 1 (N*i)).
    rewrite (add_comm 1 (N*i)).
    rewrite (add_comm ((N*i+1)*x2) (N*i+1)).
    reflexivity.
Qed.

Lemma coprime_sequence i j n N :
  δ n N -> i < j <= n -> (N*i + 1) ⊥ (N*j + 1).
Proof.
  intros [_ H] [Hij Hjn].
  destruct Hij as [m Hm].
  rewrite <- Hm.
  apply coprime_neighbour.
  apply H. split.
  - apply pos_S.
  - apply (le_trans (S m) j n).
    + rewrite <- Hm. apply le_add_l.
    + exact Hjn.
Qed.


Lemma beta_base L a b :
  exists N, a < N /\ b < N /\ δ L N.
Proof.
  destruct (exists_all_divisors (S L * S a * S b)) as (N&H1&H2).
  exists N. split; [|split].
  - apply lt_of_S_le.
    apply (divides_leq (S a) N).
    + exact H1.
    + apply H2. split.
      * apply pos_S.
      * apply (le_trans (S a) (S L * S a) (S L * S a * S b)).
        -- apply le_mul_l. apply pos_S.
        -- apply le_mul_r. apply pos_S.
  - apply lt_of_S_le.
    apply (divides_leq (S b) N).
    + exact H1.
    + apply H2. split.
      * apply pos_S.
      * apply le_mul_l. apply mul_pos; [apply pos_S | apply pos_S].
  - split.
    + exact H1.
    + intros i [Hi Hil]. apply H2. split.
      * exact Hi.
      * apply (le_trans i L (S L * S a * S b)); [exact Hil|].
        apply (le_trans L (S L) (S L * S a * S b)).
        -- apply lt_le. apply lt_S_diag.
        -- apply (le_trans (S L) (S L * S a) (S L * S a * S b)).
           ++ apply le_mul_r. apply pos_S.
           ++ apply le_mul_r. apply pos_S.
Qed.

(*--------------------------------------------------------------------
                            Beta Function                             
--------------------------------------------------------------------*)

Definition Rem x d r := exists q, x = q*d + r /\ r < d.
(* the i-th coding modulus for base N (the modulus [β'] reduces modulo);
   written [N ₍ i ₎] *)
Definition modulus N i := N * S i + 1.
Notation "N ₍ i ₎" := (modulus N i) (at level 2, format "N ₍ i ₎").
Definition β' X N i r := Rem X (N*S i + 1) r.

Lemma beta_surj' X N i :
  exists r, β' X N i r.
Proof.
  unfold β', Rem.
  destruct (Euclid (N * S i + 1) X) as (q & r & E & Hiff).
  exists r, q. split.
  - exact E.
  - apply Hiff. apply pos_add_1.
Qed.

Lemma beta_init' a :
  exists X N, β' X N 0 a.
Proof.
  exists a, a. unfold β', Rem. exists 0. split.
  - rewrite mul_O_l, add_O_l. reflexivity.
  - rewrite mul_1_r. exists 0. reflexivity.
Qed.

Lemma Rem_inj x d r1 r2 :
  Rem x d r1 -> Rem x d r2 -> r1 = r2.
Proof.
  intros (q1&[E1 H1]) (q2&[E2 H2]).
  assert (q1*d+r1 = q2*d+r2) as E by (rewrite <- E1, <- E2; reflexivity).
  destruct (Euclid_unique d q1 r1 q2 r2 H1 H2 E) as [_ Hr]. exact Hr.
Qed.

Fact beta_bound' X N i r :
  β' X N i r -> r <= X.
Proof. intros [q [Hq _]]. exists (q * (N * S i + 1)). rewrite Hq. apply add_comm. Qed.

(*--------------------------------------------------------------------
                      Chinese Remainder Theorem
--------------------------------------------------------------------*)

(* Adding a multiple of the modulus (indeed of any multiple [m] of [d])
   leaves the remainder unchanged. *)
Lemma rem_add_mult x d r m :
  d <d m -> Rem x d r -> Rem (x + m) d r.
Proof.
  intros [m' Hm] [q [Hq Hr]]. exists (q + m'). split; [| exact Hr].
  rewrite Hq, Hm, mul_add_distr_r.
  rewrite (add_assoc (q*d) r (d*m')).
  rewrite (add_comm r (d*m')).
  rewrite (mul_comm d m').
  rewrite (add_assoc (q*d) (m'*d) r).
  reflexivity.
Qed.

(* One CRT gluing step: since [w] is invertible mod [P+1], we can add a
   multiple of [w] to [x] to force any chosen remainder [a] mod [P+1]. *)
Lemma crt_extend x w P a :
  w ⊥ (P + 1) -> a < P + 1 ->
  exists t, Rem (x + w * t) (P + 1) a.
Proof.
  intros [Hpos [u [k Hu]]] Ha.
  exists (u * (x * P + a)). exists (x + k * (x * P + a)). split; [| exact Ha].
  rewrite <- (mul_assoc w u (x*P+a)), Hu.
  rewrite (mul_add_distr_r ((P+1)*k) 1 (x*P+a)), mul_1_l.
  rewrite (mul_assoc (P+1) k (x*P+a)), (mul_comm (P+1) (k*(x*P+a))).
  rewrite (mul_add_distr_r x (k*(x*P+a)) (P+1)).
  rewrite (add_comm (k*(x*P+a)*(P+1)) (x*P+a)).
  rewrite <- (add_assoc x (x*P+a) (k*(x*P+a)*(P+1))).
  rewrite (add_assoc (x*(P+1)) (k*(x*P+a)*(P+1)) a).
  rewrite (add_comm (k*(x*P+a)*(P+1)) a).
  rewrite <- (add_assoc (x*(P+1)) a (k*(x*P+a)*(P+1))).
  f_equal.
  rewrite (mul_add_distr_l x P 1), mul_1_r.
  rewrite <- (add_assoc x (x*P) a).
  f_equal. apply add_comm.
Qed.

(* A number [D] divisible by every modulus [N' ₍ i ₎] (i <= L) and coprime
   to [e], built as their product. *)
Lemma coprime_prod L N' e :
  (forall i, i <= L -> e ⊥ N' ₍ i ₎) ->
  exists D, (forall i, i <= L -> N' ₍ i ₎ <d D) /\ e ⊥ D.
Proof.
  induction L as [|L IH]; intros Hcop.
  - exists (N' ₍ 0 ₎). split.
    + intros i Hi. destruct Hi as [k Hk]. apply add_eq_O in Hk as [-> _].
      apply divides_refl.
    + apply Hcop. apply le_refl.
  - assert (forall i, i <= L -> e ⊥ N' ₍ i ₎) as Hcop'.
    { intros i Hi. apply Hcop. apply (le_trans i L (S L)); [exact Hi | apply lt_le; apply lt_S_diag]. }
    destruct (IH Hcop') as [D [Hdvd HcD]].
    exists (D * N' ₍ S L ₎). split.
    + intros i Hi. destruct Hi as [k Hk]. destruct k as [|k].
      * rewrite add_O_r in Hk. subst i. exists D. apply mul_comm.
      * assert (i <= L) as HiL by (apply lt_S_le; exists k; exact Hk).
        apply (divides_transitivity D); [apply Hdvd; exact HiL | exists (N' ₍ S L ₎); reflexivity].
    + apply coprime_product; [exact HcD | apply Hcop; apply le_refl].
Qed.

(* the residue [target] for the coding task: match X below the cut-off L,
   take the value a at L *)
Definition target X N a L i r := (i < L -> β' X N i r) /\ (i = L -> r = a).

(* Chinese Remainder Theorem, specialised to the beta-coding situation.
   First-order: it quantifies only over numbers; the moduli [N' ₍ i ₎]
   are pairwise coprime and each admits a residue meeting the [target], so
   some code [X'] realises the target at every position.  The induction
   generalises the top value [a]. *)
Lemma CRT L X N a N' :
  (forall i, i <= L -> exists r, r < N' ₍ i ₎ /\ target X N a L i r) ->
  (forall i j, i < j <= L -> N' ₍ i ₎ ⊥ N' ₍ j ₎) ->
  exists X', forall i, i <= L -> exists r, β' X' N' i r /\ target X N a L i r.
Proof.
  revert a. induction L as [|L IH]; intros a Hres Hcop.
  - destruct (Hres 0 (le_refl 0)) as [r [Hr HQ]].
    exists r. intros i Hi. destruct Hi as [k Hk]. apply add_eq_O in Hk as [-> _].
    exists r. split; [| exact HQ]. exists 0. split; [rewrite mul_O_l, add_O_l; reflexivity | exact Hr].
  - destruct (Hres L (lt_le _ _ (le_lt_S _ _ (le_refl L)))) as [aL [HaL_lt [HaL_beta _]]].
    specialize (HaL_beta (le_lt_S L L (le_refl L))).
    assert (Hres_aL : forall i, i <= L -> exists r, r < N' ₍ i ₎ /\ target X N aL L i r).
    { intros i Hi. destruct (trichotomy i L) as [Hlt | [Heq | Hgt]].
      - destruct (Hres i (lt_le _ _ (le_lt_S _ _ Hi))) as [r [Hr [Hbeta _]]].
        exists r. split; [exact Hr | split].
        + intros _. apply Hbeta. apply (lt_trans i L (S L)); [exact Hlt | apply lt_S_diag].
        + intros HeqL. exfalso. rewrite HeqL in Hlt. apply (lt_irrefl L). exact Hlt.
      - subst i. exists aL. split; [exact HaL_lt | split].
        + intros HLL. exfalso. apply (lt_irrefl L). exact HLL.
        + intros _. reflexivity.
      - exfalso. apply (le_lt_absurd L i); [exact Hi | exact Hgt]. }
    assert (Hcop' : forall i j, i < j <= L -> N' ₍ i ₎ ⊥ N' ₍ j ₎).
    { intros i j [Hij Hj]. apply Hcop. split; [exact Hij | apply (le_trans j L (S L)); [exact Hj | apply lt_le; apply lt_S_diag]]. }
    destruct (IH aL Hres_aL Hcop') as [x0 Hx0].
    destruct (coprime_prod L N' (N' ₍ S L ₎)) as [D [HDdvd HDcop]].
    { intros i Hi. apply coprime_symmetry. apply Hcop. split; [apply le_lt_S; exact Hi | apply le_refl]. }
    destruct (Hres (S L) (le_refl (S L))) as [aSL [HaSL_lt [_ HaSL_eq]]].
    specialize (HaSL_eq eq_refl). subst aSL.
    destruct (crt_extend x0 D (N' * S (S L)) a) as [t Ht].
    { apply coprime_symmetry. exact HDcop. }
    { exact HaSL_lt. }
    exists (x0 + D * t). intros i Hi. destruct Hi as [ki Hki]. destruct ki as [|ki].
    + rewrite add_O_r in Hki. subst i.
      exists a. split; [exact Ht | split].
      * intros HSLlt. exfalso. apply (lt_irrefl (S L)). exact HSLlt.
      * intros _. reflexivity.
    + assert (i <= L) as HiL by (apply lt_S_le; exists ki; exact Hki).
      destruct (Hx0 i HiL) as [r [Hrem [HQ1 HQ2]]].
      exists r. split.
      * apply rem_add_mult; [| exact Hrem].
        apply (divides_transitivity D); [apply HDdvd; exact HiL | exists t; reflexivity].
      * split.
        -- intros _. destruct (trichotomy i L) as [Hlt | [Heq | Hgt]].
           ++ apply HQ1. exact Hlt.
           ++ subst i. rewrite (HQ2 eq_refl). exact HaL_beta.
           ++ exfalso. apply (le_lt_absurd L i); [exact HiL | exact Hgt].
        -- intros HiSL. exfalso. rewrite HiSL in HiL. apply (le_lt_absurd L (S L)); [exact HiL | apply lt_S_diag].
Qed.

Theorem beta_coding' :
  forall L X N a, exists N' X',
  (forall i, i < L -> exists r, β' X N i r /\ β' X' N' i r) /\ β' X' N' L a.
Proof.
  intros L X N a.
  destruct (beta_base (S L) X a) as (N' & HX & Ha & HN').
  (* residue family: for i < L reuse X's remainder at N ₍ i ₎;
     at i = L install the new value a. *)
  assert (Hres : forall i, i <= L -> exists r, r < N' ₍ i ₎ /\ target X N a L i r).
  { intros i Hi. destruct (trichotomy i L) as [Hlt | [Heq | Hgt]].
    - destruct (beta_surj' X N i) as [r Hr].
      exists r. split; [| split].
      + apply (lt_le_trans r N' (N' ₍ i ₎)).
        * apply (le_lt_trans r X N'); [apply (beta_bound' X N i); exact Hr | exact HX].
        * apply (le_trans N' (N' * S i) (N' ₍ i ₎)); [apply le_mul_r; apply pos_S | apply le_add_r].
      + intros _. exact Hr.
      + intros HeqL. exfalso. rewrite HeqL in Hlt. apply (lt_irrefl L). exact Hlt.
    - subst i. exists a. split; [| split].
      + apply (lt_le_trans a N' (N' ₍ L ₎)); [exact Ha|].
        apply (le_trans N' (N' * S L) (N' ₍ L ₎)); [apply le_mul_r; apply pos_S | apply le_add_r].
      + intros HL. exfalso. apply (lt_irrefl L). exact HL.
      + intros _. reflexivity.
    - exfalso. apply (le_lt_absurd L i); [exact Hi | exact Hgt]. }
  (* the moduli are pairwise coprime *)
  assert (Hcop : forall i j, i < j <= L -> N' ₍ i ₎ ⊥ N' ₍ j ₎).
  { intros i j [Hij Hj]. apply (coprime_sequence (S i) (S j) (S L) N' HN').
    split; [apply lt_S_mono; exact Hij | apply lt_le_S; apply le_lt_S; exact Hj]. }
  destruct (CRT L X N a N' Hres Hcop) as [X' HX'].
  exists N', X'. split.
  - intros i HiL. destruct (HX' i (lt_le _ _ HiL)) as [r [Hrem [HQ1 _]]].
    exists r. split; [apply HQ1; exact HiL | exact Hrem].
  - destruct (HX' L (le_refl L)) as [r [Hrem [_ HQ2]]].
    rewrite <- (HQ2 eq_refl). exact Hrem.
Qed.

(*--------------------------------------------------------------------
                      Cantor Pairing Relation                         
--------------------------------------------------------------------*)

Definition Cantor x y n := (x + y)*S (x + y) + 2*y = 2*n.
Definition Next x y u v :=
     (x =  0 ->   u = S y /\ v = 0  )
  /\ (x <> 0 -> S u = x   /\ v = S y).

Fact C01 n :
  Cantor 0 0 n <-> n = 0.
Proof.
  unfold Cantor. cbn. split.
  - intros H. rewrite add_O_r in H. symmetry in H. apply add_eq_O in H as [Hn _]. exact Hn.
  - intros ->. reflexivity.
Qed.

Fact C02 x y :
  Cantor x y 0 <-> x = 0 /\ y = 0.
Proof.
  unfold Cantor. split.
  - intros H. rewrite mul_O_r in H. apply add_eq_O in H as [H1 _]. apply mul_eq_O in H1 as [H1|H1].
    + apply add_eq_O. exact H1.
    + exfalso. apply (net_S_O (x + y)). exact H1.
  - intros [-> ->]. cbn. reflexivity.
Qed.

Fact C1 {y n} :
  Cantor 0 y n <-> Cantor (S y) 0 (S n).
Proof.
  unfold Cantor.
  rewrite (add_O_l y), (mul_O_r 2), (add_O_r (S y)), (add_O_r ((S y) * S (S y))).
  rewrite mul_S_SS, (mul_2_S n).
  split.
  - intros ->. reflexivity.
  - intros H. apply (add_cancel_r 2). exact H.
Qed.

Fact C2 {x y n} :
  Cantor (S x) y n <-> Cantor x (S y) (S n).
Proof.
  unfold Cantor.
  rewrite !(add_S_l x y), !(add_S_r x y).
  rewrite (mul_2_S y), (mul_2_S n).
  rewrite <- (add_assoc (S (x + y) * S (S (x + y))) (2 * y) 2).
  split.
  - intros ->. reflexivity.
  - intros H. apply (add_cancel_r 2). exact H.
Qed.

Lemma Code_Next {x y u v n} :
  Next x y u v -> Cantor x y n <-> Cantor u v (S n).
Proof.
  intros [H0 Hpos]. destruct x as [|x].
  - destruct (H0 eq_refl) as [-> ->]. apply C1.
  - destruct (Hpos (net_S_O x)) as [Hu ->].
    assert (u = x) as -> by congruence.
    apply C2.
Qed.

Fact Next_O y : Next 0 y (S y) 0.
Proof. split; [intros _; split; reflexivity | intros Hne; exfalso; apply Hne; reflexivity]. Qed.

Fact Next_S x y : Next (S x) y x (S y).
Proof. split; [intros H; exfalso; apply (net_S_O x); exact H | intros _; split; reflexivity]. Qed.

Lemma Zero_or_Next u v :
  (u = 0 /\ v = 0) \/ (exists x y, Next x y u v).
Proof.
  destruct v as [|v].
  - destruct u as [|u].
    + left. split; reflexivity.
    + right. exists 0, u. apply Next_O.
  - right. exists (S u), v. apply Next_S.
Qed.

Lemma Next_inj x y u v u' v' :
  Next x y u v -> Next x y u' v' -> u = u' /\ v = v'.
Proof.
  intros [Ha H] [Ha' H']. destruct x as [|x].
  - destruct (Ha eq_refl) as [Hu Hv], (Ha' eq_refl) as [Hu' Hv']. split; congruence.
  - destruct (H (net_S_O x)) as [Hu Hv], (H' (net_S_O x)) as [Hu' Hv']. split; congruence.
Qed.

Theorem Cantor_inj1 {x y n n'} :
  Cantor x y n -> Cantor x y n' -> n = n'.
Proof.
  unfold Cantor. intros H H'. apply mul_2_inj. rewrite <- H, <- H'. reflexivity.
Qed.

Theorem Cantor_inj2 {n x x' y y'} :
  Cantor x y n -> Cantor x' y' n -> x = x' /\ y = y'.
Proof.
  revert x x' y y'.
  induction n as [|n IH]; intros u u' v v'.
  - intros [Hu Hv]%C02 [Hu' Hv']%C02. split; congruence.
  - destruct (Zero_or_Next u v) as [[-> ->]|Huv].
    + intros H%C01 _. exfalso. apply (net_S_O n). exact H.
    + destruct (Zero_or_Next u' v') as [[-> ->]|Huv'].
      * intros _ H%C01. exfalso. apply (net_S_O n). exact H.
      * destruct Huv as (x&y&Hnext), Huv' as (x'&y'&Hnext').
        intros H1%(Code_Next Hnext) H2%(Code_Next Hnext').
        destruct (IH _ _ _ _ H1 H2); subst.
        eapply Next_inj; eauto.
Qed.

Lemma Next_total x y :
  exists u v, Next x y u v.
Proof.
  destruct x as [|x].
  - exists (S y), 0. apply Next_O.
  - exists x, (S y). apply Next_S.
Qed.

Theorem Cantor_surj1 :
  forall n, exists x y, Cantor x y n.
Proof.
  induction n as [|n (x & y & IH)].
  - exists 0, 0. apply C02. split; reflexivity.
  - destruct (Next_total x y) as (u & v & Hnext).
    exists u, v. apply (Code_Next Hnext). exact IH.
Qed.

Lemma even_consec k :
  exists m, k * S k = 2 * m.
Proof.
  induction k as [|k [m Hm]].
  - exists 0. rewrite mul_O_l, mul_O_r. reflexivity.
  - exists (m + S k).
    rewrite mul_S_SS, Hm, mul_add_distr_l, mul_2_S, add_assoc. reflexivity.
Qed.

Theorem Cantor_surj2 :
  forall x y, exists n, Cantor x y n.
Proof.
  intros x y.
  destruct (even_consec (x + y)) as [m Hm].
  exists (m + y). unfold Cantor.
  rewrite Hm, mul_add_distr_l. reflexivity.
Qed.


(* Using the Cantor pairing we can construct β with only 3 arguments  *)
Definition β c i r := exists X N, Cantor X N c /\ β' X N i r.
 
Theorem beta_init a :
  exists c, β c 0 a.
Proof.
  destruct (beta_init' a) as (X & N & H).
  destruct (Cantor_surj2 X N) as [c Hc].
  exists c, X, N. split.
  - exact Hc.
  - exact H.
Qed.

Theorem beta_surj c i :
  exists r, β c i r.
Proof.
  destruct (Cantor_surj1 c) as (x&n&H).
  destruct (beta_surj' x n i) as [r Hr].
  now exists r, x, n.
Qed.

Theorem beta_inj {c i r1 r2} :
  β c i r1 -> β c i r2 -> r1 = r2.
Proof.
  intros (x&n&C1&R1) (x2&n2&C2&R2).
  specialize (Cantor_inj2 C1 C2) as [<-<-].
  eapply Rem_inj; eauto.
Qed.

Theorem beta_coding N c a:
  exists c', (forall i, i < N -> exists r, β c i r /\ β c' i r) /\ β c' N a.
Proof.
  destruct (Cantor_surj1 c) as (x&n&H).
  destruct (beta_coding' N x n a) as (n'&x'&H').
  destruct (Cantor_surj2 x' n') as [c' Hc'].
  exists c'. split.
  - intros i Hi. destruct H' as [H' _].
    apply H' in Hi as [r Hr]. 
    exists r. split.
    + exists x, n. split; auto. apply Hr.
    + exists x', n'. split; auto. apply Hr.
  - exists x', n'. tauto.
Qed.

(*--------------------------------------------------------------------
                          Corollaries
--------------------------------------------------------------------*)

Corollary beta_meta N (a : net -> net) :
  exists c, forall i, i < S N -> β c i (a i).
Proof.
  induction N as [|N [c Hc]].
  - destruct (beta_init (a 0)) as [c Hc].
    exists c. intros i Hi. apply lt_S_split in Hi as [->|Hi].
    + exact Hc.
    + exfalso. apply (nlt_O i). exact Hi.
  - destruct (beta_coding (S N) c (a (S N))) as [c' [Hc'1 Hc'2]].
    exists c'. intros i Hi. apply lt_S_split in Hi as [->|H].
    + exact Hc'2.
    + specialize (Hc i H).
      destruct (Hc'1 i H) as [r [Hr1 Hr2]].
      assert (r = a i) as -> by (apply (beta_inj Hr1 Hc)).
      exact Hr2.
Qed.

(*  Is there a code (i.e. sequence) which tells us exactly when       
    the i-th sequence is non-zero at the i-th position? NO!         *)
Corollary beta_diagonal :
  ~ exists c, forall i, β c i 0 <-> (exists x, β i i (S x)).
Proof.
  intros [c Hc]. specialize (Hc c) as [H1 H2].
  destruct (beta_surj c c) as [[|n] Hr].
  - destruct (H1 Hr) as [x Hx].
    apply (beta_inj Hr) in Hx. exfalso. apply (net_S_O x). symmetry. exact Hx.
  - enough (β c c 0) as H.
    { apply (beta_inj Hr) in H. exfalso. apply (net_S_O n). exact H. }
    apply H2. exists n. exact Hr.
Qed.
