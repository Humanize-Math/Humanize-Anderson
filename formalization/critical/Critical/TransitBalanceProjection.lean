import Critical.TransitBalanceEdge
import Critical.TransitBalanceSpeed

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance transitBalanceProjectionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {step : ∀ n, (v n).Retained} {ρ J : ℝ}


theorem projected_prices (step : ∀ n, (v n).Retained)
    (hl : Tendsto (length v) atTop atTop) (r : Reference v)
    (he : ∀ n, WideRecord W φ m L B J (v n).p) (hr : ρ < 1/2) :
    ∃ d e : ℕ → ℝ, Fades (length v) ρ d ∧ Fades (length v) ρ e ∧
      (∀ᶠ n in atTop, 0 ≤ d n ∧ (step n).Matched (coefficient (r.G n)) (d n)) ∧
      (∀ᶠ n in atTop, 0 ≤ e n ∧ ∀ x : ℝ, radiusTime x ≤ (v n).cut →
      edgeError (v n).p.a x (coefficient (r.G n)) ≤ e n) := by
  let η (n : ℕ) := 1/Real.sqrt (length v n)
  have ht := Fades.sqrt hl hr 1
  have ha := ht.plain.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/32))
  have hs : Tendsto (fun n => Real.sqrt (length v n) *
      Real.exp (-(β*length v n))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using (exp_cost q.beta (1/2)).comp hl
  have hh : ∀ᶠ n in atTop, 2*(v n).cut ≤ η n := by
    filter_upwards [hs.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n hn
    have hj : (step n).k + 1 ≤ (v n).p.r.k := (step n).prior.trans_lt (v n).inside
    have hu : (v n).cut ≤ Real.exp (-(β*length v n)) :=
      (step n).next.le.trans (((v n).p.r.last _ hj).trans (Real.exp_le_exp.mpr
        (by change -2*β*(v n).p.N ≤ -(β*(v n).p.i.length)
            linarith only [mul_le_mul_of_nonneg_left (he n).origin.high q.setup.beta.le])))
    have hp : 0 < Real.sqrt (length v n) := Real.sqrt_pos.mpr (v n).p.i.length_pos
    rw [show η n = 1/Real.sqrt (length v n) from rfl,le_div_iff₀ hp]
    linarith only [hn,mul_le_mul_of_nonneg_left hu hp.le]
  refine ⟨_,_,ht.scale traceFee,ht.scale edgeFee,?_⟩
  rw [← eventually_and]
  filter_upwards [ha,hh] with n hη hn
  obtain ⟨G,hG,hg,ha,hx⟩ := (he n).matrix
  have hc : coefficient (r.G n) = coefficient G := by
    apply (div_left_inj' (sq_pos_of_pos (v n).p.i.coupling_pos).ne').mp
    exact (Visit.Retained.strength_clock (r.clock n)).trans
      (Visit.Retained.strength_clock hx).symm
  have hω : (v n).p.a.ω = matrixSymbol G := by rw [ha]; rfl
  have hp := traceFee_pos
  have hη' : 0 ≤ η n := by unfold η; positivity
  have hd : 0 ≤ edgeFee := by unfold edgeFee; positivity
  rw [hc]
  refine ⟨⟨mul_nonneg hp.le hη',(projected_loop hη' hη hg).2,?_⟩,mul_nonneg hd hη',?_⟩
  · intro x hy
    exact matched_trace hη' hη hg hω (Mass.pos x)
      (by linarith only [hn,hy,(v n).positive])
  intro x hy
  exact projected_edges hη' hη hg hω (by linarith only [hn,hy])

end Critical.Shield.Alarm.OffBall.Source.Mark

