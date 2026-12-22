import Critical.MeterScreenDiff

/-! Local measurements with frozen kinetic parameters. Their
anchor estimate concerns a single grid and contains no insertion
or change-of-grid fee. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalFrozenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


variable {d : ℝ}

structure FrozenRead (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    (d : ℝ) (Y : ∀ {A}, Gauge W φ m B A → ℝ → State → ℝ) where
  read : ∀ {A}, Gauge W φ m B A → Input → ℝ
  active : ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
    ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → Site W φ m B J R N L n w →
    w ∈ r.domain N n ∧ NearLip (read g) w ∧
      ∀ a ∈ (r.tests N n).good w, LocalRay (read g) w (direction a) (fieldCost r.K N r.c)
  anchor : ∀ {n : ℕ} {L A M : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M)
    {x z : State}, N ≤ A → A ≤ M → M ≤ L → L ≤ 2*N →
    (n:ℝ) ≤ A → M ≤ (n:ℝ)+1 →
    dist (kinetic x) (kinetic z) ≤ (1/(n:ℝ)^4)/2 →
    Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
    |Y g M x - read g (-M,x,z)| ≤ sensitivity r.K N r.δ d * ‖kinetic x - kinetic z‖

structure FrozenMeasurements (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop where
  scalar : Nonempty (FrozenRead W φ m B J R N r 1
    (fun {_} g M x => g.scanClock M x (-N/100)))
  entries : ∀ i l : Fin 4, i ≤ l → Nonempty (FrozenRead W φ m B J R N r N
    (fun {_} g M x => g.scanMatrix M x (-N/100) i l))

variable {Y : ∀ {A}, Gauge W φ m B A → ℝ → State → ℝ}
  {Z : ∀ {M}, Gauge W φ m B M → State → ℕ → ℝ}

def FrozenRead.instrument (h : FrozenRead W φ m B J R N r d Y)
    (hs : ∀ {A M L : ℝ} (g : Gauge W φ m B A) (v : Gauge W φ m B M) {x : State},
      N ≤ A → A ≤ M → M ≤ L → L ≤ 2*N → M ≤ (⌊A⌋₊:ℝ)+1 →
      Trajectory.Body.Safe β J M x → Through (v.sample x) P (-β*L) R →
      ∀ j < (v.sample x).r.k, -N/100 ∈ (v.sample x).r.arc j →
        |Z v x j - Y g M x| ≤ fieldCost r.K N r.c/4) :
    Instrument W φ m B J R N r d Z where
  read := h.read
  active := h.active
  compare := by
    intro n L A M g v x z hn hl hm hL ha hu hk hx hv j hj ht
    have hh : M ≤ (⌊A⌋₊:ℝ)+1 := hu.trans (add_le_add_right
      (Nat.cast_le.mpr (Nat.le_floor ha)) _)
    have h₁ := hs g v hn hl hm hL hh hx hv j hj ht
    have h₂ := h.anchor g v hn hl hm hL ha hu hk hx hv
    have h₃ := (abs_nonneg _).trans h₁
    exact (abs_sub_le _ (Y g M x) _).trans
      (add_le_add (by linarith only [h₁,h₃]) h₂)

theorem FrozenMeasurements.meter (h : FrozenMeasurements W φ m B J R N r)
    (hs : Gauge.ScreenDiff W φ m B J R N (fieldCost r.K N r.c/4)) :
    MeterTests W φ m B J R N r := by
  constructor
  · refine ⟨h.scalar.some.instrument ?_⟩
    intro A M L g v x hn hl hm hL ha hx hv j hj ht
    exact (hs g v hn hl hm hL ha hx hv j hj ht).1
  intro i l hi
  refine ⟨(h.entries i l hi).some.instrument ?_⟩
  intro A M L g v x hn hl hm hL ha hx hv j hj ht
  exact (hs g v hn hl hm hL ha hx hv j hj ht).2 i l

end Critical.Shield.Method.Vary
