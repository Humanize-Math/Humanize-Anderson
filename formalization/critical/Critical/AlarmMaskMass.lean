import Critical.AlarmMaskTight
import FixedMass.PhysicalJumpFromGap
import FixedMass.PhysicalReferenceEnergyEnvelope

/-! Dyadic mass decay controls the actual complex response in all
physical balls of the radii used in previous insertions. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


open Metric

namespace HalfMask

def cut (y : UnitTorus) (r : ℝ) (u : UnitTorusL2) :=
  restrictedTorusL2 (closedBall y r) isClosed_closedBall.measurableSet u

theorem dyadic {F : ℕ → UnitTorusL2} {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    {s M B θ : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (hθ : 1/2 ≤ θ) (hθ' : θ < 1)
    (hb : ∀ n, ‖F n‖ ≤ B)
    (he : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ y, torusLocalMass
      (unitGaugeCube y (s*(1/2:ℝ)^j*R n) 1) (F n) ≤ M*θ^j) :
    ∃ C p : ℝ, 0 ≤ C ∧ 0 < p ∧ ∀ r > 0, ∀ᶠ n in atTop, ∀ y : UnitTorus, ∀ b : ℝ,
      0 ≤ b → b ≤ R n*r → ‖cut y b (F n)‖^2 ≤ C*r^p := by
  classical
  let a := (1/2:ℝ)
  let d₀ := s/Real.pi
  let r (k : ℕ) := d₀*a^k
  have ha : 0 < a := by norm_num [a]
  have ha' : a < 1 := by norm_num [a]
  have ht : 0 < θ := ha.trans_le hθ
  have hd : 0 < d₀ := div_pos hs Real.pi_pos
  have hr (k : ℕ) : 0 < r k := mul_pos hd (pow_pos ha _)
  have hl := Real.log_neg ha ha'
  let p := Real.log θ/Real.log a
  have hp : 0 < p := div_pos_of_neg_of_neg (Real.log_neg ht hθ') hl
  have hqa : a^p = θ := by
    rw [Real.rpow_def_of_pos ha]
    have he : Real.log a*p = Real.log θ := by dsimp only [p]; field_simp [hl.ne]
    rw [he,Real.exp_log ht]
  have hdp (k : ℕ) : (r k)^p = d₀^p*θ^k := by
    rw [show r k = d₀*a^k from rfl,Real.mul_rpow hd.le (pow_nonneg ha.le _),← Real.rpow_natCast a,
      ← Real.rpow_mul ha.le,mul_comm (k:ℝ) p,Real.rpow_mul ha.le,hqa,Real.rpow_natCast]
  have hDecay : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').const_mul d₀
  let C := (M/(d₀^p))*(2:ℝ)^p + B^2/(d₀^p)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,p,hC,hp,fun b hb' => ?_⟩
  have hd₀p : 0 < d₀^p := Real.rpow_pos_of_pos hd _
  by_cases h : d₀ ≤ b
  · filter_upwards with n y w _ _
    have hn : ‖cut y w (F n)‖ ≤ B :=
      (norm_restrictedTorusL2_le_global _ _ _).trans (hb n)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
      ((div_mul_cancel₀ _ hd₀p.ne').symm.le.trans
        (mul_le_mul (le_add_of_nonneg_left (by positivity))
          (Real.rpow_le_rpow hd.le h hp.le) hd₀p.le hC))
  have hh : ∃ k, r k < b := (hDecay.eventually (Iio_mem_nhds hb')).exists
  have hPos : 0 < Nat.find hh := by
    apply Nat.pos_of_ne_zero
    intro hk
    have hu := Nat.find_spec hh
    simp only [hk,r,pow_zero,mul_one] at hu
    exact h hu.le
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
  have hlo : b ≤ r k := le_of_not_gt (Nat.find_min hh (by omega : k < Nat.find hh))
  have hhi : r k ≤ 2*b := by
    have hu := Nat.find_spec hh
    rw [hk,show r (k+1) = r k*(1/2) by unfold r a; rw [pow_succ,mul_assoc]] at hu
    linarith only [hu]
  filter_upwards [he k] with n hn y w _ hw'
  let σ := s*a^k*R n
  have hh' : 0 < σ := mul_pos (mul_pos hs (pow_pos ha _)) (hR _)
  have hsub : closedBall y w ⊆ unitGaugeCube y σ 1 := by
    have hball : w ≤ σ/Real.pi := (hw'.trans
      (mul_le_mul_of_nonneg_left hlo (hR _).le)).trans_eq (by unfold r d₀ σ; ring)
    have hsub := closedBall_subset_unitGaugeCube y hh' (div_pos hh' Real.pi_pos).le
    rw [show Real.pi^2*(σ/Real.pi)^2/σ^2 = 1 by field_simp] at hsub
    exact (closedBall_subset_closedBall hball).trans hsub
  have hsmall : (r k)^p ≤ (2:ℝ)^p*b^p := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hb'.le]
    exact Real.rpow_le_rpow (hr k).le hhi hp.le
  rw [cut,restrictedTorusL2_norm_sq]
  calc
    _ ≤ torusLocalMass (unitGaugeCube y σ 1) (F n) :=
      integral_mono_measure (Measure.restrict_mono hsub le_rfl) (.of_forall fun _ => sq_nonneg _)
        ((Lp.memLp (F n)).integrable_norm_pow (p := 2) (by decide)).restrict
    _ ≤ M*θ^k := hn y
    _ = M/(d₀^p)*(r k)^p := by rw [hdp,← mul_assoc,div_mul_cancel₀ _ hd₀p.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ M/d₀^p)).trans
      (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))

end HalfMask

theorem Series.small_mass (x : Series v z) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hl : Tendsto (length v) atTop atTop) (d : ℕ) (f : EuclideanRealL2) :
    ∃ r : ℕ → ℝ, Summable r ∧ (∀ i, 0 < r i) ∧ ∀ i : ℕ, ∀ᶠ n in atTop,
      d+i < (v n).j → ∀ y : UnitTorus, ‖HalfMask.cut y (2*(v n).cellRadius (d+i))
        ((x.track n).u d f)‖ ≤ r i := by
  obtain ⟨s,M,θ,hs,hM,hθ,ht,he⟩ := x.dyadic_mass hr hl d f
  obtain ⟨C,p,hC,hp,h⟩ := HalfMask.dyadic (fun n => (v n).radius_pos) hs hM hθ ht
    (x.bound d f) (by
      intro j
      filter_upwards [he j] with n hn
      simpa only [Window.L,div_eq_mul_inv,inv_inv] using hn)
  let a := shrink q
  let b := Real.sqrt (a^p)
  let K := Real.sqrt ((C+1)*(2:ℝ)^p)
  have ha : 0 < a := shrink_pos q
  have hb : 0 < b := Real.sqrt_pos.mpr (Real.rpow_pos_of_pos ha _)
  have hk : 0 < K := by unfold K; positivity
  have hb' : b < 1 := by
    have h₁ : b^2 = a^p := Real.sq_sqrt (by positivity)
    have h₂ : a^p < 1 := Real.rpow_lt_one ha.le (shrink_lt _) hp
    nlinarith only [h₁,h₂]
  refine ⟨fun i => K*b^i,(summable_geometric_of_lt_one hb.le hb').mul_left _,
    fun _ => by positivity,fun i => ?_⟩
  filter_upwards [h (2*a^i) (by positivity)] with n hn hi y
  have hw := (v n).cellRadius_pos (d+i)
  have hu : 2*(v n).cellRadius (d+i) ≤ (v n).radius*(2*a^i) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (((v n).cellRadii hi).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha.le (shrink_lt q).le
        (Nat.le_add_left _ _)) (v n).radius_pos.le)) zero_le_two
  refine le_of_sq_le_sq ((hn y _ (by positivity) hu).trans ?_) (by positivity)
  have hk' : K^2 = (C+1)*(2:ℝ)^p := Real.sq_sqrt (by positivity)
  have hb₂ : b^2 = a^p := Real.sq_sqrt (by positivity)
  rw [mul_pow,hk',← pow_mul,Nat.mul_comm i,pow_mul,hb₂,Real.mul_rpow (by norm_num)
    (pow_nonneg ha.le _),← Real.rpow_natCast a,← Real.rpow_mul ha.le,mul_comm (i:ℝ) p,
    Real.rpow_mul ha.le,Real.rpow_natCast,mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end Critical.Shield.Alarm
