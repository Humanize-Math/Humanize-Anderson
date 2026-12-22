import PaperAlignment.CommonPrescribedFace
import PaperAlignment.CommonPrescribedJet
import Critical.MeterRecursion

/-! Strong measurability on the original sample space for the actual
course with the prescribed symbol at every decision. -/
noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance commonPrescribedMeasuredFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

section
variable {Z : Type} [MeasurableSpace Z] {s δ : ℝ} {Gₐ : KineticMatrix}
  {hₐ : matrixCube Gₐ (1/8)} (p : Exposure Z hₐ s δ)

theorem Exposure.strong (hv : StronglyMeasurable p.bare.V) : StronglyMeasurable p.resolved := by
  let a := Lens.principal p.bare.ref
  let L := (matrixHeat Gₐ hₐ).L s
  have hf : Continuous (fun x : Set.range p.bare.V => Annular.green a L x.val) := by
    refine (continuousOn_iff_continuous_restrict (f:=Annular.green a L)
      (s:=Set.range p.bare.V)).mp ?_
    rintro _ ⟨z,rfl⟩
    exact (Annular.smooth (show IsUnit (Annular.denominator a L (p.bare.V z)) from (p.graph_rule z).1)).continuousAt.continuousWithinAt
  have hh : StronglyMeasurable (rangeFactorization p.bare.V) :=
    (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).mp hv
  have he : (fun x : Set.range p.bare.V => Annular.green a L x.val) ∘
      rangeFactorization p.bare.V = p.resolved := funext fun z => (p.graph_rule z).2.symm
  rw [← he]
  exact hf.comp_stronglyMeasurable hh
end

namespace Face
local instance commonPrescribedMeasuredSpace : MeasurableSpace C(UnitTorus,ℝ) := borel _
local instance commonPrescribedMeasuredBorel : BorelSpace C(UnitTorus,ℝ) := ⟨rfl⟩

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {Gₐ : KineticMatrix} (hₐ : matrixCube Gₐ (1/128)) {B s : ℝ}
  (a : Face W φ m (Gₐ := Gₐ) B s)
local notation "g" => enlarge a.cube (show (1:ℝ)/16 ≤ 1/8 by norm_num)
local notation "gₐ" => enlarge hₐ (show (1:ℝ)/128 ≤ 1/8 by norm_num)

theorem strong_pre (j : ℕ) : StronglyMeasurable ((a.source hₐ).pre j).V := by
  let f := m.rawRule W a.r (matrixHeat Gₐ gₐ) (⌊a.i.length⌋₊:ℝ)
  let d := sample φ (Seed.copy W 0) B a.i a.c (matrixKinetic a.G g)
  let hn := a.ready.start.good.2.1.1
  induction j with
  | zero =>
    exact (Seed.continuous_potential B a.i.strength a.i.ε (a.c-1)).neg.comp_stronglyMeasurable
      (Resampling.field_measurable φ (Seed.copy W 0) a.i).stronglyMeasurable
  | succ k ih =>
    let b := ((f.flow a.r hn d).layer d k).start
    let T := Screen.CutHeat.operator (div_pos (a.r.pos (k+1)) (sq_pos_of_pos hn))
      (Seed.χ_measurable (a.r.t (k+1))) (Seed.χ_range (a.r.t (k+1)))
    let U := Gauge.insertCLM q.setup.M (a.r.t (k+1)) T
    have he : ((a.source hₐ).pre (k+1)).V = fun z => b.V z + U (f.m k b z) := by
      funext z
      change _ = b.V z + Screen.correction q.setup.M (a.r.t (k+1)) T
        (Screen.multiplication (f.m k b z))
      rw [← f.change a.r hn d k z]
      rfl
    rw [he]
    exact ih.add (U.continuous.comp_stronglyMeasurable (f.meas k b).stronglyMeasurable)

theorem strong_view : StronglyMeasurable (a.view hₐ).resolved :=
  (a.view hₐ).strong (a.strong_pre hₐ a.j)

#print axioms strong_view
end Face
end Critical.Shield.Prescribed
