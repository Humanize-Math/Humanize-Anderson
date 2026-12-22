import Critical.LocalFees
import Critical.LocalParam

/-! The two input tapes seen after a change of variables still agree
outside the deterministic enlargement of the resampling region. -/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

private theorem forget {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (mix μ k t).map Prod.snd = μ := by
  ext s hs
  rw [Measure.map_apply measurable_snd hs,mix,Measure.finset_sum_apply]
  have hm (x : Cells.Mask k) : Measurable (Prod.mk x : Z → Cells.Mask k × Z) :=
    measurable_const.prodMk measurable_id
  simp only [Measure.smul_apply,Measure.map_apply (hm _) (hs.preimage measurable_snd),smul_eq_mul]
  change (∑ x : Cells.Mask k, ENNReal.ofReal (Cells.weight x t) * μ s) = _
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun x _ => Cells.weight_nonneg x ht),
    Cells.total,ENNReal.ofReal_one,one_mul]

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

variable (t : Fin (r.tiles j).n) {p₀ : ℝ} (p : Parametrization (m.pairLaw W φ i r j t n p₀))
local instance : MeasurableSpace p.X := p.space

theorem read_pairs (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    p.ν.map (fun z => (p.read z).2) = (twin P).map (m.pairData W φ i r j t n) := by
  change p.ν.map (Prod.snd ∘ p.read) = _
  rw [← Measure.map_map measurable_snd p.measurable,p.law]
  exact forget _ _ hp

theorem read_input (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    p.ν.map (fun z => (p.read z).2.1) = (supply P).map (m.data W φ i r j) := by
  change p.ν.map (Prod.fst ∘ fun z => (p.read z).2) = _
  rw [← Measure.map_map measurable_fst p.measurable.snd,m.read_pairs W φ i r j t p hp,
    Measure.map_map measurable_fst (m.measurable_pairData W φ i r j t n)]
  exact m.refresh_law W φ i r j t n

theorem read_reference (hp : p₀ ∈ Set.Icc (0:ℝ) 1) :
    p.ν.map (fun z => (p.read z).2.2) = (supply P).map (m.data W φ i r j) := by
  change p.ν.map (Prod.snd ∘ fun z => (p.read z).2) = _
  rw [← Measure.map_map measurable_snd p.measurable.snd,m.read_pairs W φ i r j t p hp,
    Measure.map_map measurable_snd (m.measurable_pairData W φ i r j t n)]
  exact m.reference_law W φ i r j

theorem read_outside (hp : p₀ ∈ Set.Icc (0:ℝ) 1) (hj : j < r.k) :
    ∀ᵐ z ∂p.ν, ∀ b, ∀ y : UnitTorus,
      m.cellRadius r n j + 2*m.padding φ i r j < dist y ((r.tiles j).center t) →
      (p.read z).2.1 b y = (p.read z).2.2 b y := by
  let Q (z : Tape j × Tape j) := ∀ b, ∀ y : UnitTorus,
    m.cellRadius r n j + 2*m.padding φ i r j < dist y ((r.tiles j).center t) →
    z.1 b y = z.2 b y
  have hc : IsClosed {z | Q z} := by
    simp only [Q, Set.setOf_forall]
    refine isClosed_iInter fun b => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    exact isClosed_eq ((continuous_eval_const y).comp ((continuous_apply b).comp continuous_fst))
      ((continuous_eval_const y).comp ((continuous_apply b).comp continuous_snd))
  letI : BorelSpace FieldSample := ⟨rfl⟩
  have hm := hc.measurableSet
  have he : ∀ᵐ z ∂p.ν.map (fun z => (p.read z).2), Q z := by
    rw [m.read_pairs W φ i r j t p hp]
    exact (ae_map_iff (m.measurable_pairData W φ i r j t n).aemeasurable hm).mpr
      (m.refresh_outside W φ i r j t n hj)
  exact (ae_map_iff p.measurable.snd.aemeasurable hm).mp he

theorem read_exterior (hp : p₀ ∈ Set.Icc (0:ℝ) 1) (hn' : 1 ≤ n) (hj : j < r.k)
    {ρ : ℝ} (hρ : 2*(m.cellRadius r n j + m.padding φ i r j) ≤ ρ) :
    let l := m.staged i r B c d a hn j j
    ∀ᵐ z ∂p.ν, ∀ γ : Bool, ∀ f : UnitTorusL2,
      (∀ᵐ y ∂(volume : Measure UnitTorus), dist y ((r.tiles j).center t) ≤ ρ → f y = 0) →
      (l.sample (Function.update (p.read z).1 t γ)).V (p.read z).2.1 f =
        (l.sample (p.read z).1).V (p.read z).2.2 f := by
  intro l
  have hh : Real.sqrt (r.t (j+1)) ≤ m.cellRadius r n j := by
    rw [cellRadius,add_mul,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (mul_pos m.dependency_pos hn).le (Real.sqrt_nonneg _))
  have hs : 0 ≤ m.padding φ i r j :=
    (mul_nonneg i.positive.le φ.radius_nonneg).trans (le_max_left _ _)
  filter_upwards [m.read_outside W φ i r j t p hp hj] with z he γ f hf
  exact m.exterior i r B c d a hn j hn' hj t he
    (hh.trans (le_add_of_nonneg_right (by positivity))) _ γ f
      (hf.mono fun _ h h₀ => h (by linarith only [h₀,hρ]))

end Method
end Critical.Shield
