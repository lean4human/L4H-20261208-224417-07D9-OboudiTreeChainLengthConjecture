import Target
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue

open SimpleGraph Polynomial

def Six.tree (p : Fin 6 → Fin 6) : SimpleGraph (Fin 6) :=
  fromRel (fun a b => p b = a)

instance Six.adj (p : Fin 6 → Fin 6) : DecidableRel (Six.tree p).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ (p b = a ∨ p a = b)))

theorem Six.eval (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (x : ℝ) :
    (oboudiIndependencePolynomial G).eval x =
      ∑ r ∈ Finset.range 7, ((G.indepSetFinset r).card : ℝ) * x ^ r := by
  unfold oboudiIndependencePolynomial
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  congr 4

-- H(6,5), H(6,4), H(6,3), T(2,3,3) and P6, in descending order.
abbrev Six.g0 := Six.tree ![0, 0, 0, 0, 0, 0]

theorem Six.t0 : Six.g0.IsTree := by
  rw [isTree_iff_connected_and_card, connected_iff_exists_forall_reachable]
  constructor
  · refine ⟨0, ?_⟩
    have r1 : Six.g0.Reachable 0 1 := Adj.reachable (by decide)
    have r2 : Six.g0.Reachable 0 2 := Adj.reachable (by decide)
    have r3 : Six.g0.Reachable 0 3 := Adj.reachable (by decide)
    have r4 : Six.g0.Reachable 0 4 := Adj.reachable (by decide)
    have r5 : Six.g0.Reachable 0 5 := Adj.reachable (by decide)
    intro w
    fin_cases w <;> first | exact Reachable.rfl | assumption
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide +kernel

theorem Six.e0 (x : ℝ) : (oboudiIndependencePolynomial Six.g0).eval x =
    1 + 6*x + 10*x^2 + 10*x^3 + 5*x^4 + 1*x^5 := by
  rw [Six.eval]
  have h0 : (Six.g0.indepSetFinset 0).card = 1 := by decide +kernel
  have h1 : (Six.g0.indepSetFinset 1).card = 6 := by decide +kernel
  have h2 : (Six.g0.indepSetFinset 2).card = 10 := by decide +kernel
  have h3 : (Six.g0.indepSetFinset 3).card = 10 := by decide +kernel
  have h4 : (Six.g0.indepSetFinset 4).card = 5 := by decide +kernel
  have h5 : (Six.g0.indepSetFinset 5).card = 1 := by decide +kernel
  have h6 : (Six.g0.indepSetFinset 6).card = 0 := by decide +kernel
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6]
  norm_num

abbrev Six.g1 := Six.tree ![0, 0, 0, 0, 0, 1]

theorem Six.t1 : Six.g1.IsTree := by
  rw [isTree_iff_connected_and_card, connected_iff_exists_forall_reachable]
  constructor
  · refine ⟨0, ?_⟩
    have r1 : Six.g1.Reachable 0 1 := Adj.reachable (by decide)
    have r2 : Six.g1.Reachable 0 2 := Adj.reachable (by decide)
    have r3 : Six.g1.Reachable 0 3 := Adj.reachable (by decide)
    have r4 : Six.g1.Reachable 0 4 := Adj.reachable (by decide)
    have r5 : Six.g1.Reachable 0 5 := r1.trans (Adj.reachable (by decide))
    intro w
    fin_cases w <;> first | exact Reachable.rfl | assumption
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide +kernel

theorem Six.e1 (x : ℝ) : (oboudiIndependencePolynomial Six.g1).eval x =
    1 + 6*x + 10*x^2 + 7*x^3 + 2*x^4 + 0*x^5 := by
  rw [Six.eval]
  have h0 : (Six.g1.indepSetFinset 0).card = 1 := by decide +kernel
  have h1 : (Six.g1.indepSetFinset 1).card = 6 := by decide +kernel
  have h2 : (Six.g1.indepSetFinset 2).card = 10 := by decide +kernel
  have h3 : (Six.g1.indepSetFinset 3).card = 7 := by decide +kernel
  have h4 : (Six.g1.indepSetFinset 4).card = 2 := by decide +kernel
  have h5 : (Six.g1.indepSetFinset 5).card = 0 := by decide +kernel
  have h6 : (Six.g1.indepSetFinset 6).card = 0 := by decide +kernel
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6]
  norm_num

abbrev Six.g2 := Six.tree ![0, 0, 0, 0, 1, 1]

theorem Six.t2 : Six.g2.IsTree := by
  rw [isTree_iff_connected_and_card, connected_iff_exists_forall_reachable]
  constructor
  · refine ⟨0, ?_⟩
    have r1 : Six.g2.Reachable 0 1 := Adj.reachable (by decide)
    have r2 : Six.g2.Reachable 0 2 := Adj.reachable (by decide)
    have r3 : Six.g2.Reachable 0 3 := Adj.reachable (by decide)
    have r4 : Six.g2.Reachable 0 4 := r1.trans (Adj.reachable (by decide))
    have r5 : Six.g2.Reachable 0 5 := r1.trans (Adj.reachable (by decide))
    intro w
    fin_cases w <;> first | exact Reachable.rfl | assumption
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide +kernel

theorem Six.e2 (x : ℝ) : (oboudiIndependencePolynomial Six.g2).eval x =
    1 + 6*x + 10*x^2 + 6*x^3 + 1*x^4 + 0*x^5 := by
  rw [Six.eval]
  have h0 : (Six.g2.indepSetFinset 0).card = 1 := by decide +kernel
  have h1 : (Six.g2.indepSetFinset 1).card = 6 := by decide +kernel
  have h2 : (Six.g2.indepSetFinset 2).card = 10 := by decide +kernel
  have h3 : (Six.g2.indepSetFinset 3).card = 6 := by decide +kernel
  have h4 : (Six.g2.indepSetFinset 4).card = 1 := by decide +kernel
  have h5 : (Six.g2.indepSetFinset 5).card = 0 := by decide +kernel
  have h6 : (Six.g2.indepSetFinset 6).card = 0 := by decide +kernel
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6]
  norm_num

abbrev Six.g3 := Six.tree ![0, 0, 0, 0, 1, 2]

theorem Six.t3 : Six.g3.IsTree := by
  rw [isTree_iff_connected_and_card, connected_iff_exists_forall_reachable]
  constructor
  · refine ⟨0, ?_⟩
    have r1 : Six.g3.Reachable 0 1 := Adj.reachable (by decide)
    have r2 : Six.g3.Reachable 0 2 := Adj.reachable (by decide)
    have r3 : Six.g3.Reachable 0 3 := Adj.reachable (by decide)
    have r4 : Six.g3.Reachable 0 4 := r1.trans (Adj.reachable (by decide))
    have r5 : Six.g3.Reachable 0 5 := r2.trans (Adj.reachable (by decide))
    intro w
    fin_cases w <;> first | exact Reachable.rfl | assumption
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide +kernel

theorem Six.e3 (x : ℝ) : (oboudiIndependencePolynomial Six.g3).eval x =
    1 + 6*x + 10*x^2 + 5*x^3 + 0*x^4 + 0*x^5 := by
  rw [Six.eval]
  have h0 : (Six.g3.indepSetFinset 0).card = 1 := by decide +kernel
  have h1 : (Six.g3.indepSetFinset 1).card = 6 := by decide +kernel
  have h2 : (Six.g3.indepSetFinset 2).card = 10 := by decide +kernel
  have h3 : (Six.g3.indepSetFinset 3).card = 5 := by decide +kernel
  have h4 : (Six.g3.indepSetFinset 4).card = 0 := by decide +kernel
  have h5 : (Six.g3.indepSetFinset 5).card = 0 := by decide +kernel
  have h6 : (Six.g3.indepSetFinset 6).card = 0 := by decide +kernel
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6]
  norm_num

abbrev Six.g4 := Six.tree ![0, 0, 1, 2, 3, 4]

theorem Six.t4 : Six.g4.IsTree := by
  rw [isTree_iff_connected_and_card, connected_iff_exists_forall_reachable]
  constructor
  · refine ⟨0, ?_⟩
    have r1 : Six.g4.Reachable 0 1 := Adj.reachable (by decide)
    have r2 : Six.g4.Reachable 0 2 := r1.trans (Adj.reachable (by decide))
    have r3 : Six.g4.Reachable 0 3 := r2.trans (Adj.reachable (by decide))
    have r4 : Six.g4.Reachable 0 4 := r3.trans (Adj.reachable (by decide))
    have r5 : Six.g4.Reachable 0 5 := r4.trans (Adj.reachable (by decide))
    intro w
    fin_cases w <;> first | exact Reachable.rfl | assumption
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide +kernel

theorem Six.e4 (x : ℝ) : (oboudiIndependencePolynomial Six.g4).eval x =
    1 + 6*x + 10*x^2 + 4*x^3 + 0*x^4 + 0*x^5 := by
  rw [Six.eval]
  have h0 : (Six.g4.indepSetFinset 0).card = 1 := by decide +kernel
  have h1 : (Six.g4.indepSetFinset 1).card = 6 := by decide +kernel
  have h2 : (Six.g4.indepSetFinset 2).card = 10 := by decide +kernel
  have h3 : (Six.g4.indepSetFinset 3).card = 4 := by decide +kernel
  have h4 : (Six.g4.indepSetFinset 4).card = 0 := by decide +kernel
  have h5 : (Six.g4.indepSetFinset 5).card = 0 := by decide +kernel
  have h6 : (Six.g4.indepSetFinset 6).card = 0 := by decide +kernel
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6]
  norm_num

-- A root in [-1/3,0] bounds the greatest root from below.
theorem Six.compare {G H : SimpleGraph (Fin 6)}
    (h0 : (oboudiIndependencePolynomial G).eval 0 = 1)
    (hl : (oboudiIndependencePolynomial G).eval (-1/3) < 0)
    (hne : (oboudiIndependencePolynomial G).eval 1 ≠ (oboudiIndependencePolynomial H).eval 1)
    (h : ∀ x : ℝ, -1/3 ≤ x → x ≤ 0 →
      (oboudiIndependencePolynomial G).eval x ≤ (oboudiIndependencePolynomial H).eval x) :
    oboudiGraphGt G H := by
  classical
  refine ⟨?_, fun e => hne (by rw [e])⟩
  let p := oboudiIndependencePolynomial G
  have hp : p ≠ 0 := by
    intro e
    change p.eval 0 = 1 at h0
    simp [e] at h0
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ)/3 ≤ 0)
    p.continuous.continuousOn (show (0:ℝ) ∈ Set.Icc (p.eval (-1/3)) (p.eval 0) from
      ⟨hl.le, by change p.eval 0 = 1 at h0; rw [h0]; norm_num⟩)
  have hf : {x : ℝ | p.eval x = 0}.Finite := Polynomial.finite_setOfPred_isRoot hp
  have hm : z ∈ hf.toFinset := hf.mem_toFinset.mpr he
  let m := hf.toFinset.max' ⟨z, hm⟩
  have hz' : z ≤ m := Finset.le_max' _ z hm
  refine ⟨m, ⟨hf.mem_toFinset.mp (Finset.max'_mem _ _), ?_⟩, ?_⟩
  · intro y hy
    exact Finset.le_max' _ y (hf.mem_toFinset.mpr hy)
  · intro x hx
    exact h x ((hz.1.trans hz').trans hx.1) hx.2

theorem Six.signs (x : ℝ) (hl : -1/3 ≤ x) (hr : x ≤ 0) :
    x^3 ≤ 0 ∧ x^3 + x^4 ≤ 0 ∧ x^5 ≤ 0 := by
  have hc : x^3 ≤ 0 := by simpa [pow_succ] using mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hr
  refine ⟨hc, ?_, ?_⟩
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (by linarith : 0 ≤ 1+x)]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg x)]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  have hc : oboudiTreeChain [Six.g0, Six.g1, Six.g2, Six.g3, Six.g4] := by
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro G (rfl|rfl|rfl|rfl|rfl)
      · exact Six.t0
      · exact Six.t1
      · exact Six.t2
      · exact Six.t3
      · exact Six.t4
    · simp [List.pairwise_cons]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      all_goals
        apply Six.compare
        · simp only [Six.e0, Six.e1, Six.e2, Six.e3]
          norm_num
        · simp only [Six.e0, Six.e1, Six.e2, Six.e3]
          norm_num
        · simp only [Six.e0, Six.e1, Six.e2, Six.e3, Six.e4]
          norm_num
        · intro x hl hr
          obtain ⟨ha, hb, hd⟩ := Six.signs x hl hr
          simp only [Six.e0, Six.e1, Six.e2, Six.e3, Six.e4]
          linarith only [ha, hb, hd]
  exact (by decide : ¬ (5 + 2 ≤ 6)) (claim 6 _ hc)
