import Critical.JointCrowded

/-! Any fixed exponential error exponent is available for the
simultaneous packing estimate. Its count is independent of the
power governing the observation radius. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Alarm
open scoped FixedMass Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 95000

variable {β N T : ℝ} {s : Setup β}

private theorem packing_rate (h : 0 < β) (C H : ℝ) :
    ∃ k : ℕ, 0 < k ∧ ∀ d : ℕ, ∀ᶠ N in atTop, ∀ L : ℝ, N ≤ L →
      |C| *L*(Real.exp (5*L)*((3^4*L^(4*d))^k * Real.exp (-(β/2*k)*L))) ≤
        Real.exp (-H*N) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((|H|+6)/(β/2))
  have hβ : 0 < β/2 := by positivity
  have hk' : |H|+6 ≤ β/2*k := by rw [mul_comm]; exact ((div_lt_iff₀ hβ).mp hk).le
  refine ⟨k,by exact_mod_cast (show (0:ℝ) < k from lt_trans (by positivity) hk),?_⟩
  intro d
  let m := 4*d*k+1
  let A := |C| *(3^4)^k
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑m) 1 zero_lt_one).const_mul A
  rw [mul_zero] at ht
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (0:ℝ)] with N hN h₀
  intro L hL
  have hl := h₀.trans hL
  have he := (hT L (hN.trans hL)).le
  rw [Real.rpow_natCast] at he
  have hex : Real.exp (5*L+(-(β/2*k)*L)) ≤ Real.exp (-(1:ℝ)*L+(-H*N)) := by
    refine Real.exp_le_exp.mpr ?_
    linarith only [mul_le_mul_of_nonneg_right hk' hl,
      mul_le_mul_of_nonneg_right (le_abs_self H) h₀,
      mul_le_mul_of_nonneg_left hL (abs_nonneg H)]
  calc
    _ = A*L^m * Real.exp (5*L+(-(β/2*k)*L)) := by
      unfold A m
      rw [Real.exp_add,pow_succ,pow_mul,mul_pow]
      ring
    _ ≤ A*L^m * Real.exp (-(1:ℝ)*L+(-H*N)) :=
      mul_le_mul_of_nonneg_left hex (by unfold A; positivity)
    _ = A*(L^m*Real.exp (-(1:ℝ)*L))*Real.exp (-H*N) := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le he

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {L B : ℝ} {q : Plan β}
  (m : Method q.setup)

theorem packing_rare (prof : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (H : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, ∀ᶠ N : ℝ in atTop,
    ∀ {i : Cutoff} {c x : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))
      (hn : 0 < (⌊i.length⌋₊:ℝ)) (b : Mesh q.setup N (micro L B i)),
      let p := physical W φ m L B N i c x hG hn b
      p.Origin W φ L B →
      (∀ j < b.k, p.trusted (supply P) j) →
      (supply P).real {z | ¬ m.packed W φ i b hn hG c (i.length^d) K z} ≤
        Real.exp (-H*N) := by
  obtain ⟨U,hu,h⟩ := m.packing_union W φ prof hl hb
  obtain ⟨k,hk,hprice⟩ := packing_rate q.setup.beta q.setup.loss.K H
  refine ⟨(k:ℝ)*(2*(U+1)+1)^4,by positivity,fun d => ?_⟩
  filter_upwards [h,hprice d,eventually_ge_atTop (0:ℝ)] with N hN he hN'
  intro i c x G hG hn b p hp ht
  have hi : N ≤ i.length := hp.start.low
  have hi' := i.length_pos
  refine (hN hG hn b hp ht d k).trans (le_trans ?_ (he _ hi))
  exact mul_le_mul_of_nonneg_right (b.count.trans
    (mul_le_mul (le_abs_self _) hi hN' (abs_nonneg _))) (by positivity)

end Critical.Shield.Method

