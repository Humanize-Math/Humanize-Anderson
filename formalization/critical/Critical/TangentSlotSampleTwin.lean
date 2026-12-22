import Critical.TangentSlotSample
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotSampleTwinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotSampleTwinSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotSampleTwinBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)

variable {ρ : ℝ}

theorem sample_twins (g : Regime C N θ) (hd : DecisionJets W φ m B) (hs : d.DecisionSignals)
    (hk : k ≤ endIndex) (hw : w ∈ Plate β J A)
    (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (ht : A^11*(t₀) ≤ ρ) (hA : 32770 ≤ A)
    {E L : ℝ} (hh : SlotSize (d.site hk) (size₀) L E) (x : PT) (u : UnitTorus) (hu : dist x.2 u ≤ ρ/4) :
    let T (z : ℕ → Ω) := d.frozenState hk X z (ℓ₀)
    let Y := d.sampleEntry hk X x
    ∀ᵐ z ∂twins W (testing ρ u), z.1 ∈ (h₀).safe (ℓ₀) → z.2 ∈ (h₀).safe (ℓ₀) →
      ‖Y z.1 - Y z.2‖ ≤ (σ₀) * (4096*L^11*Real.sqrt E *
        ((1+‖kinetic (v₀).2.1‖)+(‖T z.1‖+‖T z.2‖))) := by
  intro T Y
  let U := testing ρ u
  obtain ⟨hi,hp,hq⟩ := d.scheduled_radius g hk
  have hn := (Twin.second ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving.ae
    (d.sample_reach hs hk X hi)
  have hn' := d.sample_represent (X:=X) hs hk x
  have h₁ : 1 ≤ A := by linarith only [hA]
  have hv := d.fit.pos hk
  have h₂ : (t₀) ≤ 2*(size₀) := hq.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hv.le (one_le_pow₀ h₁)) (by norm_num))
  have h₃ : 32770*(size₀) ≤ (window₀) := by
    rw [←mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hA
      (by positivity : 0 ≤ A^3)).trans_eq (by ring)) hp hv.le (by positivity)
  have h₄ : (size₀) ≤ (window₀) := mul_le_mul
    (pow_le_pow_right₀ h₁ (by decide)) hp hv.le (by positivity)
  have h₅ : 0 ≤ (window₀) := by positivity
  filter_upwards [d.shifted_pair g hd hs hk X hi le_rfl hw nh hB hφ hm ha ht hu,hn,
    (Twin.first ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving.ae hn',
    (Twin.second ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving.ae hn'] with z hz hT hX hY hx hy
  have hσ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  unfold Y
  rw [hX hx,hY hy,←mul_sub,norm_mul,Complex.norm_real,norm_neg,
    Real.norm_of_nonneg (show 0 ≤ (σ₀) from hσ.le)]
  refine mul_le_mul_of_nonneg_left (hh.report_compare (v₀).2.1 (T z.2) (T z.1) ?_ ?_ ?_) hσ.le
  · intro hx u h
    apply (show s.potentialAt (ℓ₀) w z.1 (u:H₀) = s.potentialAt (ℓ₀) w z.2 (u:H₀) →
        (d.site hk).b.V z.1 (u:H₀) = (d.site hk).b.V z.2 (u:H₀) by
      rw [(h₀).potential,(h₀).potential]; exact fun h => h)
    apply hz.1
    rcases h with h|h
    · filter_upwards [h] with p hp
      intro he
      apply hp
      intro hy
      apply he
      exact (dist_triangle p x.1 x.2).trans
        ((add_le_add (show dist p x.1 ≤ (size₀) from hy) hx).trans
          (by linarith only [h₃,h₅]))
    exact h.mono (by linarith only [h₄,h₅])
  · intro u v hf' hg'
    exact hz.2 hx hy _ u v (hf'.mono h₄) (hg'.mono h₄)
  · intro hxy u v hf' hg'
    rw [←inner_conj_symm]
    have he : (size₀) + (t₀) + (size₀) < dist x.2 x.1 := by
      rw [dist_comm]
      linarith only [hxy,h₂,Real.sqrt_nonneg (s.grid.t (ℓ₀+1))]
    rw [hT hy hg' hf' he,map_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
