import PaperAlignment.KineticExclusion
import PaperAlignment.KineticMovingLimit
import Critical.AlarmLocalPassage

/-! Compactness and the kinetic pairings along a fixed, possibly non-identity limit. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance movingSeriesBaseUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

variable {F : KineticMatrix} (h : F.det ≠ 0) (x : Series v z)

def CubeMatrices (F : KineticMatrix) (v : ℕ → Visit (law P : Measure (Space Ω)) scope) :=
  ∃ (G : ℕ → KineticMatrix) (hg : ∀ n, matrixCube (G n) (1/8)),
    Tendsto G atTop (𝓝 (Fᵀ*F)) ∧ ∀ n, (v n).p.a = matrixHeat (G n) (hg n)

theorem CubeMatrices.sub (a : CubeMatrices F v) {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    CubeMatrices F (v ∘ ρ) := by
  obtain ⟨G,hg,hG,ha⟩ := a
  exact ⟨G ∘ ρ,fun n => hg (ρ n),hG.comp hρ.tendsto_atTop,fun n => ha (ρ n)⟩

theorem joint_low_cube (hr : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (a : CubeMatrices F v) (p : LowIndex v z)
    (hu : ∀ n, unitTorusL2Conjugation (p n).low.u = (p n).low.u) :
    ∃ (ρ : ℕ → ℕ) (e : EuclideanRealL2), StrictMono ρ ∧
      CubeRays F (b := windows (v ∘ ρ) (z ∘ ρ)) (fun n => p (ρ n)) e ∧
      Nonempty (Series (v ∘ ρ) (z ∘ ρ)) := by
  obtain ⟨G,hg,hG,ha⟩ := a
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    have hh := Visit.period hl (fun n => (hr n).high)
    simp only [one_div] at hh
    exact hh
  obtain ⟨t,e,ht,he⟩ := extract_cube_rays (p := p) (B := m.width.B) hp
    (fun n => le_rfl) hg hG ha hu
  obtain ⟨ρ,hρ,h⟩ := select_series (b := v ∘ t) (fun n => hr (t n)) (z ∘ t)
  exact ⟨t ∘ ρ,e,ht.comp hρ,he.sub hρ,h⟩


theorem test_kinetic (x : Series v z) (hg : CubeMatrices F v) (a : TestingScale (windows v z))
    (d : ℕ) (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (fun p : ℕ × ℕ => (v p.2).time*
      (⟪a.test k p,(v p.2).p.a.D ((x.track p.2).u d f)⟫_ℂ).re)
      rareIteratedLimit (𝓝 ⟪image (Fᵀ*F) k,x.R d f⟫_ℝ) := by
  obtain ⟨G,hG,hg,ha⟩ := hg
  exact kinetic_pair a (u := fun n => (x.track n).u d f) hG hg ha
    (x.bound d f) (fun g => (x.limits d).weak g f) k

theorem test_correction (x : Series v z) (hg : CubeMatrices F v) (a : TestingScale (windows v z))
    (d : ℕ) (f : EuclideanRealL2) (k : RareWeakPDETest) {σ : ℝ} (hs : 0 < σ)
    (ht : Tendsto (fun n => ((x.track n).level d).s/(v n).time) atTop (𝓝 σ)) :
    Tendsto (fun p : ℕ × ℕ => (v p.2).time*
      (⟪a.test k p,(x.track p.2).l d f⟫_ℂ).re)
      rareIteratedLimit (𝓝 ⟪k.asLp,correction h hs (x.R d f)⟫_ℝ) := by
  obtain ⟨G,hG,hg,ha⟩ := hg
  exact testing_pair h a (u := fun n => (x.track n).u d f) hG hg ha
    (fun n => ((x.track n).level d).stage.pos)
    hs ht (x.bound d f) (fun g => (x.limits d).weak g f) k


end Critical.Modes.Anisotropic
