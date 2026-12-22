import PaperAlignment.CommonAcrossMass
import PaperAlignment.TargetCap

/-! Mass displacement for physical meshes, with no small mass corridor as an input. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonTargetMassUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

open Method.Vary.Gauge

def TerminalMassPair (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (m' : Method q'.setup) (B A M : ℝ) : Prop :=
  Nonempty (Gauge W φ m B M) ∧ Nonempty (Gauge W φ m' B M) ∧
  ∀ (s : Gauge W φ m B M) (g : Gauge W φ m' B M),
  ∀ (x : Trajectory.Body) (d e : ℝ), CouplingMatrix β M x →
    s.Capped A (d,x.2) → g.Capped A (e,x.2) →
    |d-e| ≤ (4*A+120/β)*x.2.1^2*((Real.exp (-(β*M)))^2)⁻¹

theorem terminal_pair
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ (q q' : Plan β) (m : Method q.setup) (m' : Method q'.setup),
      Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
      Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β → ∀ A : ℝ, 0 < A →
        ∀ᶠ M in atTop, TerminalMassPair W φ m m' B A M := by
  filter_upwards [paper_mass_across W φ hu] with B he
  intro q q' m m' d hh hd hδ d' hh' hd' hδ' A hA
  let J := massPrice φ B A + 1
  have hj : massPrice φ B A < J := lt_add_one _
  have hb : β ≤ 1 := by linarith only [hu]
  filter_upwards [he q q' m m' d hh hd hδ d' hh' hd' hδ' A J hA,
    eventually_ge_atTop (65536:ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2*(φ.radius+3)))] with M h hl hm
  obtain ⟨hs,hg,h⟩ := h
  refine ⟨hs,hg,?_⟩
  intro s g x e f hx ha hb'
  have he : MassInput β M (e,x.2) := ⟨hx.1,ha.1,hx.2⟩
  have hf : MassInput β M (f,x.2) := ⟨hx.1,hb'.1,hx.2⟩
  have he' := he.safe hb hl hm hj (le_refl M) (v:=s)
    (fun i hi t ht _ => (ha.2 i hi t ht).le.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hA]) (s.sample (e,x.2)).i.variance_pos.le))
  have hf' := hf.safe hb hl hm hj (le_refl M) (v:=g)
    (fun i hi t ht _ => (hb'.2 i hi t ht).le.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hA]) (g.sample (f,x.2)).i.variance_pos.le))
  let a := s.sample (e,x.2)
  let b := g.sample (f,x.2)
  have h₁ : Face a (-β*M) a.r.k :=
    ⟨le_rfl, (show a.r.logPoint a.r.k = -β*M from final_radius a) ▸ a.r.arc_left _⟩
  have h₂ : Face b (-β*M) b.r.k :=
    ⟨le_rfl, (show b.r.logPoint b.r.k = -β*M from final_radius b) ▸ b.r.arc_left _⟩
  rw [← neg_mul]
  exact h _ _ a b _ _ _ he' hf' rfl (Or.inl ⟨s,rfl⟩) (Or.inl ⟨g,rfl⟩)
    h₁ h₂ le_rfl (fun i hi t ht _ => ha.2 i hi t ht) (fun i hi t ht _ => hb'.2 i hi t ht)

#print axioms terminal_pair
end Critical.Shield.Reset
