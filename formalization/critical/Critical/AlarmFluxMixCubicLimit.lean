import Critical.AlarmFluxMixCubic
import Critical.AlarmFluxMixSmooth

/-! The mixed transport requirement reduces to a single cubic
estimate before the retained cut. The unmarked variance clock
supplies the sharper bound on its zero mode. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained}

def MixedThird (step : ∀ n, (v n).Retained) : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
    let t := (full (v n)).logRadius
    ∀ l < (step n).k, ∀ x ∈ Ioo (t l) (t (l+1)),
      volumeCost (cubicAt (v n) l x) ≤
        radiusTime x * (e n/length v n + e n*Real.exp (-(x-t 0)))

theorem cubicBudget_zero (A M : ℝ) {e h d : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => cubicBudget A M (e n) (h n) (d n)) atTop (𝓝 0) := by
  simpa only [cubicBudget,mul_zero,zero_mul,zero_add] using
    (he.add (hh.const_mul (8*M))).add
      (((((hh.const_mul (64+8*A)).mul_const M).add (hd.const_mul A))).const_mul 4)

theorem MixedThird.smooth (h : Anchors W φ L B step) (hr : Reference v)
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (p : m.Profiles) {z₁ a f : ℝ} (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f)
    (hp : PointEstimates v f z₁ a) (hm : MixedThird step) :
    MixedSmooth step := by
  have hs (n : ℕ) : (v n).p.a.ω = matrixSymbol (hr.G n) := by rw [hr.symbol n]; rfl
  obtain ⟨G,ε,_,hε,hd⟩ := h.mass ho hl hr.near hs hr.clock
  obtain ⟨_,H,hH,hh⟩ := h
  obtain ⟨F,hF,hg⟩ := hm
  obtain ⟨K,C,N,hK,_,hj⟩ := Mark.slow (L := L) (B := B) W φ m p hz₁ hu ha hf
  have hc : Tendsto (fun n => coefficient (hr.G n)) atTop (𝓝 (2*Real.pi^2)) := by
    have ht : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
      Real.continuous_sqrt.comp (continuous_id.matrix_det)
    simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
      (((ht.tendsto _).comp hr.near).const_mul (2*Real.pi^2))
  obtain ⟨R,hR,ht⟩ := scalar_small
  let D := fun n => C * billJ (length v n)
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [mul_zero] using (billJ_small.comp hl).const_mul C
  refine ⟨_,cubicBudget_zero (1200/β) ((2/(10*q.setup.δ))^2) hF hH hD,?_⟩
  filter_upwards [hd,hh,hg,hp _ hK,hl.eventually_ge_atTop N,hl.eventually_ge_atTop 1,
    hc.eventually (le_mem_nhds (by nlinarith only [Real.two_le_pi] : 2 < 2*Real.pi^2)),
    hc.eventually (ge_mem_nhds (by nlinarith only [Real.pi_le_four,Real.pi_pos] :
      2*Real.pi^2 < 100)),
    hε.eventually (ge_mem_nhds (div_pos q.beta (by norm_num : (0:ℝ) < 2400))),
    (Visit.Retained.cut_zero step ho hl).eventually (ge_mem_nhds hR)] with n hd' hh' hf' hp' hN h₁ ha' hb hε' ht'
  have hk := Visit.Retained.strength_clock (hr.clock n)
  have heq : coefficient (G n) = coefficient (hr.G n) := by
    apply (div_left_inj' (sq_pos_of_pos (v n).p.i.coupling_pos).ne').mp
    exact (Visit.Retained.strength_clock hd'.1).trans hk.symm
  obtain ⟨d,hcost⟩ := hd'.2
  rw [← heq] at hk ha' hb
  dsimp only at hf' ⊢
  intro j hj' x hx
  have hx' : x ∈ Icc ((step n).logRadius j) ((step n).logRadius (j+1)) := by
    rw [tick_same _ hj'.le,tick_same _ hj']
    exact Ioo_subset_Icc_self hx
  have hb' := (variance_control (step n) (ho n) d ha' hb hk hcost hε' hj' hx').1
  have hj'' := hj'.le.trans (step n).prior
  have he := hj (ho n) hN (full (v n)) j hj'' x (Ioo_subset_Icc_self hx)
    (hp' j hj'' x (Ioo_subset_Icc_self hx))
  have hl' := hf' j hj' x hx
  have ht₀ := tick_same (step n) (Nat.zero_le _)
  rw [← ht₀] at hl'
  have hy := cubic_cost (step n) (ho n) h₁ (fun _ hy => ht _ (Mass.pos _) (hy.trans ht'))
    hh'.2 hj' hx' hb' he hl'
  dsimp only at hy
  rw [ht₀] at hy
  exact hy

end Critical.Shield.Alarm.OffBall.Source.Mark
