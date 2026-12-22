import Critical.ContactVolumeCap
import Critical.RadialCompareLaw
import Critical.RadialCompareMean

/-! Uniform conversion of the scalar height to the fixed-reference
measurement, with the variance of the actual physical record. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N M K B L : ℝ} (q : Plan β) (m : Method q.setup)


open Topology Alarm RealAxis.HeatSymbol

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem scalm (hm : MovingProbes m) (rates : Contact.Rates) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ N in atTop, ∀ {M L B : ℝ}, N ≤ M →
    ∀ (p : Record.Point N L) (r : Mesh q.setup M (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (u : SectionAt r) (ht : Fits q.setup M ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (hg : q.setup.Good M ⌊p.i.length⌋₊) (x : ℝ),
      let a := Alarm.physical W φ m (L+1) B M p.i p.c x (matrixCube_of_upper p.symm p.cube)
        h.good.2.1.1 r
      let y := m.fixedContact W φ q p r h u ht hp hd hg
      matrixCube p.G (1/Real.sqrt N) →
      LowOrders a P u.k (-u.s) p.g rates →
      |heightAt a P u.k (-u.s) - time u.s*y.physicalMean (Seed.product P : Measure (ℕ → Ω))| ≤
        R/60*p.g^2 := by
  have hb := q.setup.beta
  have he : Tendsto (fun N => Real.exp (-2*β*N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2*β))
  have hs : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div,id] using
      (show Tendsto (fun x : ℝ => x) atTop atTop from tendsto_id).inv_tendsto_atTop.sqrt
  have hc := hs.const_mul (Contact.referenceCost rates)
  rw [mul_zero] at hc
  filter_upwards [he.eventually (ge_mem_nhds (Real.log_pos (by norm_num : (1:ℝ) < 2))),
    hs.eventually (ge_mem_nhds (show 0 < β/1024 by positivity)),
    hc.eventually (ge_mem_nhds (show 0 < R/60 by positivity))] with N hn hl hh
  intro M L B hm' p r h u ht hp hd hg x a y hG ho
  have h₁ : y.S ≤ Real.log 2 :=
    u.short.trans ((Real.exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left hm' hb.le])).trans hn)
  let b := y.source (Seed.product P) p.G (matrixCube_of_upper p.symm p.cube) rfl
  have hc' := m.fixed_control W φ q p r h ht hp hd hg u
  have hr := m.fixed_covariant W φ q p r h ht hp hd hg u hm
  have h₂ := m.fixed_tensor W φ q p r h ht hp hd hg (I := Fin 2) u x
  have hk := (m.fixed_scalar_cost W φ q p r h ht hp hd hg u x).2
  change (y.mean (Seed.product P) 0 0).re = heightAt a P u.k (-u.s) at hk
  rw [← hk]
  exact (y.compare_mean (g := p.g) (Seed.product P) b rfl hr hc' rates h₁
    (by rw [h₂]; exact ho.pair) q.setup.short (by positivity) hl hG).trans
      (mul_le_mul_of_nonneg_right hh (sq_nonneg _))

end Critical.Shield.Method
