import Critical.JointHighBulk
import Critical.AlarmMaskExterior

/-! Localization of the tested fields outside a fixed lens.
Both distance and amplitude use the observation chart. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

namespace PointCut.Look
open Point.High Set

variable {b : Look Ω m} {K V : ℝ} {v : ℕ → Look Ω m}


namespace Journey
variable (a : Journey v W φ L B J rates e K)
    (ω : ℕ → Space Ω)

private theorem tested {α δ : ℝ} (ha : 0 < α) (hd : 0 < δ) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht : 0 < t), t = α*w^2 → 4*t ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        {A : RealAxis.HeatSymbol} {D : Kinetic} {s : ℝ} (p : Medium A D s δ),
      A = matrixHeat G hG → D = matrixKinetic G hG → s = w^2 →
      Decay.Prepared p.U w heatCost → ∀ (x y : UnitTorus),
        ‖physicalHeatSmoothedKernel ht p.effective (x,y)‖ ≤
          C / w^6 * Real.exp (-γ*(dist x y/w)) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := kernel_exponential ha hd (B := heatCost) (by unfold heatCost; positivity)
  refine ⟨C,γ,hc,hγ,?_⟩
  intro w hw hu hπ t ht he hs G hG A D s p hA hD hw'
  subst A D s
  exact h hw hu hπ ht he hs hG p


theorem exterior (k : RareWeakPDETest) :
    ∃ c : Lens, (∀ y, k.value y*c.cut y = k.value y) ∧ Tendsto (fun p =>
      a.vector ω k p - (v p.2).localizer c (a.vector ω k p)) rareIteratedLimit (𝓝 0) := by
  let d := a.testing ω
  obtain ⟨c,A,M,_,hM,hk,hc⟩ := mask_lens k
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hα : 0 < d.α := by change 0 < (1:ℝ)/8; norm_num
  obtain ⟨C,γ,hC,hγ,h⟩ := tested hα hd
  obtain ⟨D,hD⟩ := spatial_cost (show 0 < γ/4 by positivity)
  have he := d.small.sqrt.const_mul (C*M*D*Real.sqrt D/(γ/4))
  rw [Real.sqrt_zero,mul_zero] at he
  have ht := d.vanishing.sqrt
  rw [Real.sqrt_zero] at ht
  have ht' := ht.const_mul (2*Real.pi)
  rw [mul_zero] at ht'
  have hu := d.vanishing.const_mul (4*d.α)
  rw [mul_zero] at hu
  refine ⟨c,hk,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [iterated_second.eventually (d.period.eventually hc),
    iterated_second.eventually (ht.eventually (ge_mem_nhds zero_lt_one)),
    iterated_second.eventually (ht'.eventually (ge_mem_nhds zero_lt_one)),
    iterated_second.eventually (hu.eventually (ge_mem_nhds zero_lt_one))]
    with p hc' h₁ h₂ h₃
  let i := p.1
  let n := p.2
  let b := v n
  let r := b.window (ω n)
  let w := Real.sqrt (d.τ p)
  let m₀ := a.medium ω p
  have hw : 0 < w := Real.sqrt_pos.mpr (d.positive p)
  have he' : b.pastTime i = w^2 := (Real.sq_sqrt (d.positive p).le).symm
  have hy : d.τ p ≤ r.t := (b.a.r.increasing (a.earlier n i) (a.valid n).level).trans
    (a.valid n).times.1
  have hl : w ≤ Real.sqrt r.t := Real.sqrt_le_sqrt hy
  have hj : b.prev i < b.a.r.k := a.earlier_mesh n i
  obtain ⟨G,hG,hD',hA⟩ := (a.valid n).record.origin.represent (b.prev i)
  have hU : Decay.Prepared m₀.U w heatCost := (a.valid n).record.origin.prepared hj (ω n) hw
    ((b.a.r.step _ hj).1.trans_eq he')
  have hs := mul_pos hα (d.positive p)
  have hs' : d.α*d.τ p = d.α*w^2 := congrArg (d.α*·) (Real.sq_sqrt (d.positive p).le).symm
  have ht₀ : 4*(d.α*d.τ p) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans h₃
  have hK := h hw (hl.trans h₁)
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans h₂) hs hs' ht₀ hG m₀ hA hD' he' hU
  have hf := exterior_response hw hγ hD r.pos hM hC (Real.sqrt_pos.mpr r.pos)
    hs m₀.effective (r.view.adjoint k.asLp) (c.onTorus (Real.sqrt r.t) r.z)
    (c.torus_range _ _) hK (hc' r rfl)
  have hr : Real.sqrt r.t = Real.exp (v n).x := Real.sqrt_sq (Real.exp_pos _).le
  rw [hr] at hf
  simp only [vector,TestingScale.test,TestingScale.S,terminalSmoothing_eq_torusFourierHeat,
    Real.sqrt_div (d.positive p).le]
  rw [hr]
  exact hf

end Journey
end PointCut.Look
end Critical.Shield.Method
