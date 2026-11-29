/- Copyright 2026 The Formal Conjectures Authors. Licensed under Apache-2.0. -/
module

public import AlonSaksSeymour.Grid
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

@[expose] public section

open SimpleGraph Finset

namespace AlonSaksSeymourConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership of the (unordered) pair `u, v` in the biclique with sides `A` and `B`. -/
def InBiclique (A B : Finset V) (u v : V) : Prop :=
  (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- A family of `k` bicliques with sides `A i`, `B i` is a **biclique partition** of `G` if the
sides are disjoint and every edge of `G` lies in exactly one of the bicliques (and every
biclique pair is an edge of `G`). -/
structure IsBicliquePartition (G : SimpleGraph V) (k : ℕ) (A B : Fin k → Finset V) : Prop where
  disjoint : ∀ i, Disjoint (A i) (B i)
  adj_iff : ∀ u v, G.Adj u v ↔ ∃ i, InBiclique (A i) (B i) u v
  unique : ∀ u v i j, InBiclique (A i) (B i) u v → InBiclique (A j) (B j) u v → i = j

/-- The **biclique partition number** `bp(G)`: the least number of edge-disjoint complete
bipartite subgraphs whose edge sets partition `E(G)`. -/
noncomputable def bicliquePartitionNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ A B : Fin k → Finset V, IsBicliquePartition G k A B}

namespace Grid

private def proj {n} (t : Fin 14) (x : Word n) (j : Fin 4) := x (slot t j)

private def leftSide {n} (t : Fin 14) (a : Fin 4 → Fin n) : Finset (Word n) :=
  univ.filter fun x => proj t x = a

private def rightSide {n} (t : Fin 14) (a : Fin 4 → Fin n) : Finset (Word n) :=
  univ.filter fun y => a 0 < proj t y 0 ∧ ∀ j, decide (a j ≠ proj t y j) = required t j

private theorem directed {n} {t : Fin 14} {a : Fin 4 → Fin n} {x y : Word n} :
    x ∈ leftSide t a ∧ y ∈ rightSide t a ↔
      proj t x = a ∧ proj t x 0 < proj t y 0 ∧ Matches t (diff x y) := by
  simp only [leftSide, rightSide, mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨rfl, h, d⟩ <;> refine ⟨rfl, h, fun j => ?_⟩
  · by_cases h : x (slot t j) = y (slot t j) <;> simpa [bit_diff, proj, h] using d j
  · by_cases h : x (slot t j) = y (slot t j) <;> simpa [bit_diff, proj, h] using d j

private theorem crossing {n} {t : Fin 14} {a : Fin 4 → Fin n} {x y : Word n} :
    InBiclique (leftSide t a) (rightSide t a) x y ↔ Matches t (diff x y) ∧
      (if proj t x 0 < proj t y 0 then proj t x else proj t y) = a := by
  change (_ ∧ _ ∨ _ ∧ _) ↔ _
  rw [and_comm (a := x ∈ rightSide t a) (b := y ∈ leftSide t a), directed, directed, diff_comm y x]
  constructor
  · rintro (⟨e, h, m⟩ | ⟨e, h, m⟩)
    · exact ⟨m, by simpa [h] using e⟩
    · exact ⟨m, by simpa [not_lt_of_gt h] using e⟩
  · rintro ⟨m, e⟩
    have hne : proj t x 0 ≠ proj t y 0 := by
      have := m 0
      simpa [bit_diff, first_diff, proj] using this
    by_cases h : proj t x 0 < proj t y 0
    · exact Or.inl ⟨by simpa [h] using e, h, m⟩
    · exact Or.inr ⟨by simpa [h] using e, lt_of_le_of_ne (le_of_not_gt h) hne.symm, m⟩

theorem partition_bound (n : ℕ) : bicliquePartitionNumber (graph n) ≤ 14 * n ^ 4 := by
  classical
  let I := Fin 14 × (Fin 4 → Fin n)
  let e := (Fintype.equivFin I).symm
  suffices bicliquePartitionNumber (graph n) ≤ Fintype.card I by simpa [I] using this
  apply Nat.sInf_le
  refine ⟨fun i => leftSide (e i).1 (e i).2, fun i => rightSide (e i).1 (e i).2, ?_⟩
  constructor
  · intro i
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (lt_irrefl _) (directed.mp ⟨hx, hy⟩).2.1
  · intro x y
    change (∃ t, Matches t (diff x y)) ↔ _
    constructor
    · rintro ⟨t, h⟩
      let a := if proj t x 0 < proj t y 0 then proj t x else proj t y
      refine ⟨e.symm (t, a), ?_⟩
      simpa using (crossing.mpr ⟨h, rfl⟩ :
        InBiclique (leftSide t a) (rightSide t a) x y)
    · rintro ⟨i, h⟩
      exact ⟨_, (crossing.mp h).1⟩
  · intro x y i j hi hj
    apply e.injective
    obtain ⟨m, a⟩ := crossing.mp hi
    obtain ⟨m', b⟩ := crossing.mp hj
    have eqt := unique_face m m'
    exact Prod.ext eqt (a.symm.trans (eqt ▸ b))

end Grid

private theorem star_partition (n : ℕ) :
    ∃ A B : Fin (n - 1) → Finset (Fin n),
      IsBicliquePartition (completeGraph (Fin n)) (n - 1) A B := by
  let A (i : Fin (n - 1)) := univ.filter fun u : Fin n => i.val = u.val
  let B (i : Fin (n - 1)) := univ.filter fun v : Fin n => i.val < v.val
  have mem {i u v} : InBiclique (A i) (B i) u v ↔
      (i.val = u.val ∧ i.val < v.val) ∨ (i.val < u.val ∧ i.val = v.val) := by
    simp [InBiclique, A, B]
  refine ⟨A, B, ?_⟩
  constructor
  · intro i
    apply Finset.disjoint_left.mpr
    intro u h h'
    simp [A, B] at h h'
    omega
  · intro u v
    change u ≠ v ↔ _
    constructor
    · intro hn
      have h : u.val ≠ v.val := fun e => hn (Fin.ext e)
      rcases lt_or_gt_of_ne h with h | h
      · exact ⟨⟨u.val, by omega⟩, mem.mpr (Or.inl ⟨rfl, h⟩)⟩
      · exact ⟨⟨v.val, by omega⟩, mem.mpr (Or.inr ⟨h, rfl⟩)⟩
    · rintro ⟨i, hi⟩ rfl
      rcases mem.mp hi with h | h <;> omega
  · intro u v i j hi hj
    apply Fin.ext
    rcases mem.mp hi with h | h <;> rcases mem.mp hj with g | g <;> omega

private theorem partition_lower {n k : ℕ} {A B : Fin k → Finset (Fin n)}
    (P : IsBicliquePartition (completeGraph (Fin n)) k A B) : n ≤ k + 1 := by
  classical
  let cut (s : Finset (Fin n)) (x : Fin n → ℝ) (u : Fin n) := if u ∈ s then x u else 0
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ × (Fin k → ℝ) :=
    { toFun := fun x => (∑ u, x u, fun i => ∑ u, cut (A i) x u)
      map_add' := by
        intro x y
        ext i <;> simp [cut, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext i <;> simp [cut, Pi.smul_apply, Finset.mul_sum] }
  have trivial (x : Fin n → ℝ) (hz : L x = 0) : x = 0 := by
    have hsum : ∑ u, x u = 0 := congrArg Prod.fst hz
    have ha (i : Fin k) : ∑ u, cut (A i) x u = 0 := congrArg (fun p => p.2 i) hz
    let D (i : Fin k) (u v : Fin n) := cut (A i) x u * cut (B i) x v
    have cross (u v : Fin n) :
        (if u = v then 0 else x u * x v) = ∑ i, (D i u v + D i v u) := by
      have term (i : Fin k) : D i u v + D i v u =
          if InBiclique (A i) (B i) u v then x u * x v else 0 := by
        have du : u ∈ A i → u ∉ B i := fun h => Finset.disjoint_left.mp (P.disjoint i) h
        have dv : v ∈ A i → v ∉ B i := fun h => Finset.disjoint_left.mp (P.disjoint i) h
        by_cases ua : u ∈ A i <;> by_cases ub : u ∈ B i <;>
          by_cases va : v ∈ A i <;> by_cases vb : v ∈ B i <;>
          simp_all [D, cut, InBiclique, mul_comm]
      simp_rw [term]
      by_cases eq : u = v
      · subst v
        have none (i) : ¬ InBiclique (A i) (B i) u u :=
          fun h => ((P.adj_iff u u).mpr ⟨i, h⟩) rfl
        simp [none]
      · obtain ⟨j, hj⟩ := (P.adj_iff u v).mp eq
        rw [ite_eq_right eq, Finset.sum_eq_single j, ite_eq_left hj]
        · intro i _ hij
          exact ite_eq_right (fun h => hij (P.unique u v i j h hj))
        · simp
    have product_sum (i : Fin k) : (∑ u, ∑ v, D i u v) = 0 := by
      simp only [D, ← Finset.mul_sum, ← Finset.sum_mul, ha, zero_mul]
    have off : (∑ u, ∑ v, if u = v then 0 else x u * x v) = 0 := by
      simp_rw [cross]
      calc
        _ = ∑ u, ∑ i, ∑ v, (D i u v + D i v u) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ i, ∑ u, ∑ v, (D i u v + D i v u) := Finset.sum_comm
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          simp_rw [Finset.sum_add_distrib]
          rw [Finset.sum_comm (f := fun u v => D i v u), product_sum, zero_add]
    have ident (u v : Fin n) : x u * x v =
        (if u = v then x v ^ 2 else 0) + (if u = v then 0 else x u * x v) := by
      by_cases h : u = v <;> simp [h, pow_two]
    have square : ∑ u, x u ^ 2 = 0 := by
      have h : (∑ u, ∑ v, x u * x v) = 0 := by simp [← Finset.mul_sum, hsum]
      have e := Finset.sum_congr (s₁ := univ) rfl (fun u _ =>
        Finset.sum_congr (s₁ := univ) rfl (fun v _ => ident u v))
      rw [e] at h
      simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, ite_true, off, add_zero] using h
    funext u
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ univ) => sq_nonneg (x j))).mp square u (mem_univ u)
    simpa using h
  have inj : Function.Injective L := by
    intro x y h
    exact sub_eq_zero.mp (trivial (x - y) (by rw [map_sub, h, sub_self]))
  simpa [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Nat.add_comm] using
    (LinearMap.finrank_le_finrank_of_injective inj)

theorem alon_saks_seymour_conjecture.variants.graham_pollak (n : ℕ) :
    bicliquePartitionNumber (completeGraph (Fin n)) = n - 1 := by
  apply le_antisymm (Nat.sInf_le (star_partition n))
  apply le_csInf (show {k | ∃ A B : Fin k → Finset (Fin n),
    IsBicliquePartition (completeGraph (Fin n)) k A B}.Nonempty from ⟨_, star_partition n⟩)
  rintro k ⟨A, B, h⟩
  have := partition_lower h
  omega

private theorem power_bound (k m : ℕ) (hm : 1 ≤ m) (hk : k ≤ (4 * m) ^ 4) :
    (k : ℝ) ^ ((6 : ℝ) / 5) ≤ (4 * (m : ℝ)) ^ 5 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ ((4 * (m : ℝ)) ^ (4 : ℕ)) ^ ((6 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) (by norm_num)
    _ = (4 * (m : ℝ)) ^ ((4 : ℝ) * (6 / 5)) :=
      (Real.rpow_natCast_mul (by positivity) 4 _).symm
    _ ≤ (4 * (m : ℝ)) ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = _ := by norm_cast

theorem alon_saks_seymour_conjecture.variants.huang_sudakov :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G : SimpleGraph V), bicliquePartitionNumber G ≤ k ∧
        (c * (k : ℝ) ^ ((6 : ℝ) / 5) : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  refine ⟨1 / 8192, by norm_num, fun k => ?_⟩
  have exists_scale : ∃ m : ℕ, k < 14 * (m + 1) ^ 4 := by
    refine ⟨k, ?_⟩
    have := le_self_pow₀ (a := k + 1) (by omega) (show 4 ≠ 0 by decide)
    omega
  let m := Nat.find exists_scale
  have upper : k < 14 * (m + 1) ^ 4 := Nat.find_spec exists_scale
  by_cases hz : m = 0
  · rw [hz] at upper
    norm_num at upper
    refine ⟨Fin 1, inferInstance, inferInstance, completeGraph _, ?_, ?_⟩
    · simp [alon_saks_seymour_conjecture.variants.graham_pollak]
    · have h := power_bound k 1 (by decide) (by norm_num; omega)
      change _ ≤ (((⊤ : SimpleGraph (Fin 1)).chromaticNumber.toNat : ℕ) : ℝ)
      rw [chromaticNumber_top]
      norm_num at h ⊢
      linarith
  · have hm : 1 ≤ m := by omega
    have : NeZero m := ⟨hz⟩
    have lower := Nat.find_min exists_scale (show m - 1 < m by omega)
    have budget : 14 * m ^ 4 ≤ k := by
      simpa only [Nat.sub_add_cancel hm, not_lt] using lower
    have scale : k ≤ (4 * m) ^ 4 := by
      have e : m + 1 ≤ 2 * m := by omega
      calc
        k ≤ 14 * (m + 1) ^ 4 := upper.le
        _ ≤ 14 * (2 * m) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)
        _ ≤ (4 * m) ^ 4 := by simp [mul_pow]; omega
    refine ⟨Grid.Word m, inferInstance, inferInstance, Grid.graph m,
      (Grid.partition_bound m).trans budget, ?_⟩
    have bound := Grid.color_bound m
    have h : m ^ 5 ≤ 8 * (Grid.graph m).chromaticNumber.toNat :=
      le_of_mul_le_mul_right (by simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using bound : m ^ 5 * m ≤ _ * m) (by omega)
    have hr : (m : ℝ) ^ 5 ≤ 8 * ((Grid.graph m).chromaticNumber.toNat : ℝ) := by
      exact_mod_cast h
    linarith [power_bound k m hm scale]

theorem alon_saks_seymour_conjecture : ¬
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.chromaticNumber ≤ bicliquePartitionNumber G + 1 := by
  intro universal
  obtain ⟨c, hc, family⟩ := alon_saks_seymour_conjecture.variants.huang_sudakov
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (2 / c))
  have hm1 := (le_max_left (1 : ℝ) (2 / c)).trans_lt hm
  have hmc := (div_lt_iff₀ hc).mp ((le_max_right (1 : ℝ) (2 / c)).trans_lt hm)
  obtain ⟨V, instF, instD, G, hb, hχ⟩ := family (m ^ 5)
  have hG := universal G
  have hG' : G.chromaticNumber ≤ ((bicliquePartitionNumber G + 1 : ℕ) : ℕ∞) := by
    simpa using hG
  have hu := ENat.toNat_le_toNat hG' (by simp)
  simp only [ENat.toNat_natCast] at hu
  have upper : (G.chromaticNumber.toNat : ℝ) ≤ (m : ℝ) ^ 5 + 1 := by
    exact_mod_cast (hu.trans (Nat.add_le_add_right hb 1))
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity)] at hχ
  norm_num at hχ
  have hp : 1 ≤ (m : ℝ) ^ 5 := one_le_pow₀ hm1.le
  nlinarith [mul_lt_mul_of_pos_right hmc (show 0 < (m : ℝ) ^ 5 by positivity)]

end AlonSaksSeymourConjecture
