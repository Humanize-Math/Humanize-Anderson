import Critical.AlarmMaskResponse

/-! Physical localization at a fixed macroscopic lens for every
admissible smoothing scale. No pointwise growth of the microscopic
potential is used. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance maskExteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}



open Mass Method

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

namespace Series.Aligned
variable {x : Series v z} {a : TestingScale (windows v z)}

theorem exterior (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)
    (k : RareWeakPDETest) :
    ∃ c : Lens, (∀ y, k.value y*c.cut y = k.value y) ∧ Tendsto (fun p =>
      let t := (v p.2).time
      let T := t • (a.S p (((x.track p.2).medium (d+p.1)).effective (a.test k p)))
      T - (v p.2).localizer c T) rareIteratedLimit (𝓝 0) := by
  obtain ⟨c,A,M,_,hM,hk,hc⟩ := mask_lens k
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hα := b.pos
  obtain ⟨C,γ,hC,hγ,h⟩ := tested hα hd
  obtain ⟨D,hD⟩ := spatial_cost (show 0 < γ/4 by positivity)
  have he := a.small.sqrt.const_mul (C*M*D*Real.sqrt D/(γ/4))
  rw [Real.sqrt_zero,mul_zero] at he
  have ht := a.vanishing.sqrt
  rw [Real.sqrt_zero] at ht
  have ht' := ht.const_mul (2*Real.pi)
  rw [mul_zero] at ht'
  have hu := a.vanishing.const_mul (4*a.α)
  rw [mul_zero] at hu
  refine ⟨c,hk,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [iterated_second.eventually (a.period.eventually hc),
    iterated_second.eventually (ht.eventually (ge_mem_nhds zero_lt_one)),
    iterated_second.eventually (ht'.eventually (ge_mem_nhds zero_lt_one)),
    iterated_second.eventually (hu.eventually (ge_mem_nhds zero_lt_one))]
    with p hc' h₁ h₂ h₃
  let i := d+p.1
  let n := p.2
  let t := x.track n
  let r := windows v z n
  let w := Real.sqrt (a.τ p)
  let m₀ := t.medium i
  have hw : 0 < w := Real.sqrt_pos.mpr (a.positive p)
  have he' : (t.level i).s = w^2 :=
    (b.time p).symm.trans (Real.sq_sqrt (a.positive p).le).symm
  have hy : a.τ p ≤ r.t := (b.time p).le.trans (t.prior i)
  have hl : w ≤ Real.sqrt r.t := Real.sqrt_le_sqrt hy
  have hj : (v n).j-i < (v n).p.r.k := (Nat.sub_le _ _).trans_lt (v n).inside
  obtain ⟨G,hG,hD',hA⟩ := (hr n).represent ((v n).j-i)
  have hU : Decay.Prepared m₀.U w heatCost := (hr n).prepared hj (z n) hw
    ((((v n).p.r.step _ hj).1.trans_eq (t.medium_time i).symm).trans_eq he')
  have hs := mul_pos hα (a.positive p)
  have hs' : a.α*a.τ p = a.α*w^2 := congrArg (a.α*·) (Real.sq_sqrt (a.positive p).le).symm
  have ht₀ : 4*(a.α*a.τ p) ≤ 1 := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans h₃
  have hK := h hw (hl.trans h₁)
    ((mul_le_mul_of_nonneg_left hl (by positivity)).trans h₂) hs hs' ht₀ hG m₀ hA hD' he' hU
  have hf := exterior_response hw hγ hD r.pos hM hC (Real.sqrt_pos.mpr r.pos)
    hs m₀.effective (r.view.adjoint k.asLp) (c.onTorus (Real.sqrt r.t) r.z)
    (c.torus_range _ _) hK (hc' r rfl)
  simp only [TestingScale.test,TestingScale.S,terminalSmoothing_eq_torusFourierHeat,
    Real.sqrt_div (a.positive p).le]
  exact hf

end Series.Aligned
end Critical.Shield.Alarm
