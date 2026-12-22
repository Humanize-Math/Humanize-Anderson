import Critical.AlarmTiltFee
import Critical.AlarmTiltField
import Critical.RadialBudget

/-! A one-sided variance bound at the central mass transfers the actual
mean to the displaced mass. The probe family and all auxiliary random
variables are unchanged. -/
noncomputable section
namespace Critical.Shield.Method.Tilt
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Shield Shield.Method Shield.Alarm Topology
open scoped FixedMass NNReal ContinuousMap InnerProductSpace
local instance alarmTiltArcInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β N M τ : ℝ} {q : Seed.Plan β} {m : Method q.setup}
  {r : Mesh q.setup N τ}
  {i j : ℕ} {n : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {L B J A : ℝ}
  {rates : Contact.Rates} {e : TailRange}
  {ρ : Cutoff} {G : KineticMatrix} {hG : matrixCube G (1/8)} {c x : ℝ}
  {r₁ : Mesh q.setup N (micro L B ρ)}
  {hn : 0 < (⌊ρ.length⌋₊:ℝ)}


open Alarm.Mass RealAxis.HeatSymbol

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem arc (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) (hd : β ≤ 10*q.δ) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (s : Mesh q.setup N (micro (L+1) B p.i))
      (h : Ready φ (Seed.copy W 0) q L B N p.i),
    Fits q.setup N ⌊p.i.length⌋₊ m.width.B → Principal p.kinetic →
    ∀ d : ℝ, |d| ≤ L*Real.exp (2*N) → |p.c-d| ≤ Real.sqrt β →
    ∀ x : ℝ, ∀ j ≤ s.k, ∀ u ∈ s.arc j,
    let a (c : ℝ) := physical W φ m (L+1) B N p.i c x (matrixCube_of_upper p.symm p.cube)
      h.1.good.2.1.1 s
    LowOrders (a p.c) P j u p.g rates →
    |heightAt (a d) P j u - heightAt (a p.c) P j u| ≤ Real.exp (-(β/2)*N) := by
  have he : Tendsto (fun N => Real.exp (-2*β*N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (show (0:ℝ) < 2*β from mul_pos (by norm_num) q.beta))
  filter_upwards [fee q.beta rates.L,MeanPath.coupling_small q,
    he.eventually (ge_mem_nhds (Real.log_pos (by norm_num : (1:ℝ)<2))),
    he.eventually (ge_mem_nhds zero_lt_one)] with N hfee hg hlog hone
  intro p s h ht hp d hmass hclose x j hj u hu a ho
  let v := s.onArc hj hu
  let p' := Vary.atMass p d hmass
  let X (c : ℝ) := Kernel.constant (courseField (a c) j u)
  have hc : Measurable (X p.c) ∧ ∀ z, |X p.c z| ≤ amplitude β N := by
    have hh := control (W := W) (φ := φ) (q := q) (m := m) p s h ht hp hd x v (v.short.trans hone)
    rw [show -v.s = u from neg_neg _] at hh
    exact hh
  have hc' : Measurable (X d) ∧ ∀ z, |X d z| ≤ amplitude β N := by
    have hh := control (W := W) (φ := φ) (q := q) (m := m) p' s h ht hp hd x v (v.short.trans hone)
    rw [show -v.s = u from neg_neg _] at hh
    exact hh
  have hvar : variance (X p.c) (supply P) ≤ rates.L := by
    have hv := variance_bound (W := W) (φ := φ) (q := q) (m := m) p s h ht hp hd hm x v (v.short.trans hlog) (rates := rates)
    rw [show -v.s = u from neg_neg _] at hv
    exact (hv ho).trans (mul_le_of_le_one_right (zero_le_one.trans rates.large)
      (pow_le_one₀ p.g_positive.le (hg.2 p.i p.size)))
  let t := (p.c-d)/p.g
  have heq : coupling p.i.strength p.i.ε*t = p.c-d := mul_div_cancel₀ _ p.g_positive.ne'
  let E := changed φ (Seed.copy W 0) B p.i
  have hE : MeasurableSet E := Seed.bad_measurable φ (Seed.copy W 0) B p.i
  have hh := compare (Seed.product P : Measure (ℕ → Ω)) (amplitude_nonneg q.beta N)
    hc.1 hc'.1 hc.2 hc'.2 hE t (fun z hz hz' =>
      scalar (m := m) (W := W) (φ := φ) (hG := matrixCube_of_upper p.symm p.cube)
        (hn := h.1.good.2.1.1) (r₁ := s) (x := x) (c := p.c) (B := B) (ρ := p.i) d t heq j u z hz hz')
  have hs : radiusTime u ≤ Real.exp (-2*β*N) := by
    have hv := v.short
    rw [time,show -v.s = u from neg_neg _] at hv
    exact hv
  rw [heightAt,heightAt,← mul_sub,abs_mul,abs_of_pos (Mass.pos u)]
  exact (mul_le_mul_of_nonneg_left hh (Mass.pos u).le).trans (hfee hvar
    (p := (supply P).real E) measureReal_nonneg h.1.price (Mass.pos u).le hs
    (tilt_small p q.beta hclose))

end Critical.Shield.Method.Tilt

