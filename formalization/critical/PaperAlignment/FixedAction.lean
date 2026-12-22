import PaperAlignment.FixedSensor
import PaperAlignment.FixedLaw
import Critical.AnnulusTransport

/-! The inverse of the actual Hamiltonian and the inverse with the
measurement screen satisfy both resolvent equations sample by sample. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

open Tangent

include hx₀ in
theorem read_relation (z : ℕ → Ω) : Rebase.Related (screen t₀ (kinetic x₀) - screen t₀ (kinetic w.2.1)) ((c₀).G z) (reaction (c₀).b t₀ (kinetic x₀) z) := by
  have hh : IsDomainInverse (addBounded ((c₀).b.A z) (screen t₀ (kinetic w.2.1))) ((c₀).G z) := by
    rw [p.mode_screen h]
    exact (c₀).inverse z
  have hv := ((p.secure_read h hx₀).solve z).1
  exact ⟨resolvent_sub hh hv,by rw [neg_sub];exact resolvent_sub hv hh⟩

include hx₀ in
theorem read_gap_norm (z : ℕ → Ω) : ‖reaction (c₀).b t₀ (kinetic x₀) z‖ * ‖(screen t₀ (kinetic x₀) - screen t₀ (kinetic w.2.1))‖ ≤ 1 := by
  have hv := ((p.secure_read h hx₀).solve z).2
  have ht := Mass.pos (-N/100)
  have hp := q.beta
  have hx := (room_small h).le
  have hd : ‖(screen t₀ (kinetic x₀) - screen t₀ (kinetic w.2.1))‖ ≤ 128*(β/256)/t₀ := by
    rw [norm_sub_rev,screen_as_corr hx,screen_as_corr hx₀.1]
    exact Reset.matrix_measurement _ _ ht (by positivity) hx₀.2
  refine (mul_le_mul hv hd (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp
  ring

def atLayer (x₀ : State) (k : Grid 4) (z : ℕ → Ω) :=
  Rebase.layer (screen t₀ (kinetic x₀) - screen t₀ (kinetic w.2.1))
    (torusOperatorMode 1 k) (refSum t₀ (kinetic x₀) k) ((c₀).G z)

def matrixSensor (hx₀ : Allows β w x₀) (k : Grid 4) :
    Sensor (c₀).G (p.atMatrix x₀ k w) (p.atLayer h x₀ k) :=
  Rebase.sensor (p.read_relation h hx₀) ((torusOperatorMode_orthonormal 1).norm_eq_one k)
    (p.read_gap_norm h hx₀) (fun z => by rw [p.atMatrix_eq h];rfl)
    (fun z => ((p.secure_read h hx₀).solve z).2)

include b hx₀ in
theorem layer_price (ha : N ≤ A) (hk : lowProbe k) (z : ℕ → Ω) :
    ‖p.atLayer h x₀ k z‖ ≤ X^5 := by
  refine ((p.read_relation h hx₀ z).layer_bound (r:=refSum t₀ (kinetic x₀) k)
    ((torusOperatorMode_orthonormal 1).norm_eq_one k) (p.read_gap_norm h hx₀ z)).trans ?_
  have h₀ : 4 ≤ X := by linarith only [b.account.large]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (ref_bound b ha hk hx₀.1) 2
  rw [sq_abs] at h₁
  exact (mul_le_mul h₀ h₁ (sq_nonneg _) b.account.pos.le).trans_eq (by ring)

end Shot
end Gauge
end Critical.Shield.Method.Vary
