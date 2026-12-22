import Critical.SamplingPair
import Critical.CollarSampling
import Critical.LocalBernoulli
import Critical.LocalSplit
import Critical.LocalFees

/-! Drawing a refreshed and a reference tape with their original
joint distribution. Only the refreshed tape is used in the causal
change of variables. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 610000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (j : ℕ) (t : Fin (r.tiles j).n) {p₀ : ℝ} (hp : p₀ ∈ Set.Icc (0:ℝ) 1)
  (z : UnitTorus) {R w : ℝ}

open Collar

abbrev Draw (k : ℕ) := (Cells.Mask k × ℝ) × FieldSample

def restLaw (R w : ℝ) :=
  (P : Measure Ω).map (φ.coordinateRemainder W i.positive (direction z R w))

instance rest_probability (R w : ℝ) : IsProbabilityMeasure (restLaw W φ i z R w) :=
  isProbabilityMeasure_map (φ.measurable_coordinateRemainder W i.positive _).aemeasurable

def drawLaw {p₀ : ℝ} (k : ℕ) (hp : p₀ ∈ Set.Icc (0:ℝ) 1) (R w : ℝ) : Measure (Draw k) :=
  ((maskLaw k hp : Measure (Cells.Mask k)).prod Sampling.coin).prod (restLaw W φ i z R w)

instance source_probability (k : ℕ) (R w : ℝ) :
    IsProbabilityMeasure (drawLaw W φ i z k hp R w) := by
  unfold drawLaw
  infer_instance

def reconstruct {k : ℕ} (f : Tape j × ℝ → Tape j) (v : Draw k × Tape j) : Experiment j k :=
  (v.1.1.1,v.2,f (v.2,v.1.1.2))

theorem reconstruct_measurable {k : ℕ} {f : Tape j × ℝ → Tape j} (hf : Measurable f) :
    Measurable (reconstruct j (k := k) f) :=
  measurable_fst.fst.fst.prodMk (measurable_snd.prodMk
    (hf.comp (measurable_snd.prodMk measurable_fst.fst.snd)))

theorem input_law (n : ℝ) :
    ((twin P).map (m.pairData W φ i r j t n)).fst =
      (Seed.product P : Measure (ℕ → Ω)).map (m.raw W φ i r j) := by
  rw [Measure.fst,Measure.map_map measurable_fst (m.measurable_pairData W φ i r j t n)]
  exact (m.refresh_law W φ i r j t n).trans (m.raw_law W φ i r j).symm

theorem reconstruction (hw : 0 < w) (hr : 0 < R) (n : ℝ) :
    let k := (r.tiles j).n
    let μ := drawLaw W φ i z k hp R w
    let v := ((‖direction z R w‖^2)⁻¹).toNNReal
    ∃ f : Tape j × ℝ → Tape j, Measurable f ∧
      ((μ.prod (Seed.product P : Measure (ℕ → Ω))).prod (gaussianReal 0 v)).map
        (fun a =>
          let y := m.splice W r j (addLine φ i.positive z R w (a.1.1.2,a.2),a.1.2)
          reconstruct j f (a.1.1,y)) = m.pairLaw W φ i r j t n p₀ := by
  intro k μ v
  let ρ := (twin P).map (m.pairData W φ i r j t n)
  haveI : IsProbabilityMeasure ρ := isProbabilityMeasure_map
    (m.measurable_pairData W φ i r j t n).aemeasurable
  have ha : Measurable (addLine φ i.positive z R w) :=
    measurable_fst.add ((Complex.continuous_ofReal.measurable.comp measurable_snd).smul measurable_const)
  have he : ((((restLaw W φ i z R w).prod (gaussianReal 0 v)).map
      (addLine φ i.positive z R w)).prod (Seed.product P : Measure (ℕ → Ω))).map
      (m.splice W r j) = ρ.fst := by
    rw [show ((restLaw W φ i z R w).prod (gaussianReal 0 v)).map
      (addLine φ i.positive z R w) = (P : Measure Ω).map (φ.sample W i.ε)
        from sampling W φ z i.positive hw hr]
    exact (m.raw_split W φ i r j).symm.trans (m.input_law W φ i r j t n).symm
  letI : BorelSpace FieldSample := ⟨rfl⟩
  letI : PolishSpace FieldSample := inferInstance
  letI : BorelSpace (Tape j) := inferInstance
  letI : PolishSpace (Tape j) := inferInstance
  obtain ⟨f,hf,hs⟩ := Sampling.sample (maskLaw k hp : Measure (Cells.Mask k)) ρ
    (restLaw W φ i z R w) (Seed.product P : Measure (ℕ → Ω)) (gaussianReal 0 v)
    ha (m.measurable_splice W r j) he
  exact ⟨f,hf,hs.trans (maskLaw_prod k hp ρ)⟩

end Critical.Shield.Method
