import PaperAlignment.FormActualPick

/-! Physical heat suprema on the cells at the precise observation scale. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Method Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance latestMeshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3500

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J L T : ℝ} {q : Plan β} {m : Method q.setup}
  {rates : Contact.Rates} {e : TailRange} {a : Course (Space Ω) m}
  {k j : ℕ}
open Method.Vary OffBall.Source Mass.Force Scan Contact.HeatBudget MeanPath


open OffBall
variable {H p : ℝ}




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


variable {f : ℕ → Frame Ω m} {E : ℕ → Set (ℕ → Ω)}

namespace FinalRow

open Classical OffBall.Source.Rows

open RealAxis.HeatSymbol
variable {σ D A c : ℝ} {hσ : 0 < σ}
variable {g : Frame Ω m} {x M : ℝ}

def grid (x : ℝ) : Seed.Cover (Real.exp x) := Classical.choice (Seed.cover (Real.exp_pos _))

def cells (g : Frame Ω m) (x : ℝ) (u : ℕ) :=
  Finset.univ.filter (fun i => g.center ∈ Metric.ball ((grid x).center i)
    (Real.exp u * Real.exp x))

def peak (g : Frame Ω m) (x : ℝ) (hσ : 0 < σ) (i : Fin (grid x).n) (ω : Space Ω) :=
  Rows.score (mul_pos hσ (Mass.pos x)) (Real.exp x) (courseField g.a (g.j+1) x)
    ((grid x).center i) ω

theorem peak_nonneg (g : Frame Ω m) (x : ℝ) (hσ : 0 < σ) (i : Fin (grid x).n) (ω : Space Ω) :
    0 ≤ peak g x hσ i ω :=
  physicalRoughKernelSupremum_nonneg _ (Real.exp_pos x) _ _

theorem cells_count (g : Frame Ω m) (x : ℝ) (hx : Real.exp x ≤ 1) (u : ℕ) :
    ((cells g x u).card:ℝ) ≤ 3^4*(Real.exp u)^4 := by
  have he := (grid x).overlap (Real.exp_pos x) hx
    (Real.exp_pos (u:ℝ)) g.center
  simp only [Set.indicator,Finset.sum_boole] at he
  rw [← mul_pow]
  exact he.trans (pow_le_pow_left₀ (by positivity)
    (by linarith only [Real.one_le_exp (Nat.cast_nonneg (α := ℝ) u)]) 4)

def crowded (g : Frame Ω m) (x : ℝ) (hσ : 0 < σ) (R : ℝ) (u k : ℕ) :=
  {ω : Space Ω | R < ((cells g x u).filter
    (fun i => 3*level k < peak g x hσ i ω)).card}

def flagged {t : ℝ} (ht : 0 < t) (w : ℝ) (V : Space Ω → UnitTorusOperator)
    {I : Type} (o : I → UnitTorus) (S : Finset I) (R Z : ℝ) :=
  {ω | R < ((S.filter (fun i => Z < Rows.score ht w V (o i) ω)).card : ℝ)}

theorem transfer {t w : ℝ} {ht : 0 < t} {V : Space Ω → UnitTorusOperator}
    {a : Course (Space Ω) m}
    (hw : 0 < w) (hf : HasTape W φ m a j w H D (OffBall.Source.raw ht ∘ V))
    (hr : ∀ ω f, unitTorusL2Conjugation (V ω f) = V ω (unitTorusL2Conjugation f))
    {I : Type} (o : I → UnitTorus) (S : Finset I) (R Z : ℝ) :
    (ν₀).real (restore W ⁻¹' flagged ht w V o S R Z) =
      (supply P).real (flagged ht w V o S R Z) := by
  obtain ⟨F,hF,_,he⟩ := hf
  let T := m.data W φ a.i a.r j
  let U (i : I) := {y | Bound (F y) w Z (o i)}ᶜ
  have hu (i) : MeasurableSet (U i) := (measurable_event hF hw _ _).compl
  have he' (ω : Space Ω) (i) : Z < Rows.score ht w V (o i) ω ↔ T ω ∈ U i := by
    change _ ↔ ¬ Bound (F (T ω)) w Z (o i)
    rw [← not_le,Rows.score_bound hw hr]
    rw [show OffBall.Source.raw ht (V ω) = F (T ω) from congrFun he ω]
  have he'' : flagged ht w V o S R Z =
      {ω | R < ((S.filter (fun i => T ω ∈ U i)).card:ℝ)} := by
    ext ω
    simp only [flagged,Set.mem_setOf_eq,he']
  rw [he'']
  have hcount := ArcCount.transfer_count W φ m a.i a.r j S U hu R
  dsimp only at hcount
  convert hcount using 1 <;> congr! 7 <;> ext i <;> simp only [Finset.mem_filter,T]

end FinalRow
end Critical.Shield.Alarm.Selection
