import PaperAlignment.AnchorPhysical

noncomputable section
namespace Critical.Shield.Prescribed
open Alarm
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set RealAxis
open scoped FixedMass InnerProductSpace ContinuousMap
local instance anchorHistoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

variable {Z : Type} [MeasurableSpace Z] {t w δ D ε : ℝ} {a b : HeatSymbol}

variable {β : ℝ} {L B N c x : ℝ} {i : Cutoff}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {G Gₐ : KineticMatrix} (hG : matrixCube G (1/8)) (hₐ : matrixCube Gₐ (1/8))
  (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh q.setup N (micro L B i))
  (fit : Fits q.setup N ⌊i.length⌋₊ m.width.B)
  (start : Start φ (Seed.copy W 0) q.setup L B N i)
  (hp : Principal (matrixKinetic G hG)) (hm : |c-1| ≤ L/i.ε^2)


theorem physical_real (j : ℕ) (ω : Space Ω) :
    PreservesReal (((physical W φ m L B N i c x hG hₐ hn r).pre j).V ω) := by
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat Gₐ hₐ
  exact ((m.rawRule W r a ⌊i.length⌋₊).paint r hn d).real_start r hn d
    ω (PreservesReal.clip B i.strength i.ε (c-1) (Resampling.field φ (Seed.copy W 0) i ω)) j

theorem physical_symbols (j : ℕ) :
    let p := physical W φ m L B N i c x hG hₐ hn r
    (p.pre j).ref.D = (matrixKinetic G hG).D ∧ p.a = matrixHeat Gₐ hₐ := by
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  let a := matrixHeat Gₐ hₐ
  exact ⟨congrArg Kinetic.D ((m.rawRule W r a ⌊i.length⌋₊).principal r hn d j),rfl⟩

include fit start hp hm

theorem physical_both (hnear : ∀ j k, |G j k - Gₐ j k| ≤ ((⌊i.length⌋₊:ℝ)^4)⁻¹)
    (hb : 32*((⌊i.length⌋₊:ℝ)^4)⁻¹ ≤ 10*q.setup.δ/8)
    (x : ℝ) (ω : Space Ω) (j : ℕ) (hj : j ≤ r.k)
    (t : ℝ) (hl : r.t j ≤ t) (hu : t ≤ (1+10*q.setup.δ/2)*r.t j) :
    let p := physical W φ m L B N i c x hG hₐ hn r
    Screen.Lower (matrixHeat Gₐ hₐ) (Screen.form ((p.pre j).A ω)) t (10*q.setup.δ) ∧
    Screen.Lower (matrixHeat G hG) (Screen.form ((p.pre j).A ω)) t (10*q.setup.δ) := by
  let d := sample φ (Seed.copy W 0) B i c (matrixKinetic G hG)
  exact Frozen.reference_both W m r hG hₐ hn d hnear hb fit start.good rfl hp
    (seed_commutes φ (Seed.copy W 0) B i c _) ω (start.clipped hm _ _) j hj t hl hu

end Critical.Shield.Prescribed
