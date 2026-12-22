import Critical.RollingMeter
import Critical.StripFace

/-! The only possible change to the mean on a fixed-radius test
between two adjacent slots occurs at an integer length. At that
point exactly two consecutive lattice parameters are involved. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure CrossingAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L : ℝ) (r : Rules) : Prop where
  jump : ∀ {M A : ℝ}, N ≤ A → A ≤ M → M ≤ L → M = (⌊A⌋₊:ℝ)+1 →
    ∀ (v : Gauge W φ m B M) (g : Gauge W φ m B A) (z : State),
    Trajectory.Body.Safe β J M z → Through (v.sample z) P (-β*L) R →
      |v.meter M z (-β*L) - g.meter M z (-β*L)| ≤ cost r N

theorem floor_boundary (hl : A ≤ M) (hh : M ≤ (⌊A⌋₊:ℝ)+1) (hm : 0 ≤ M)
    (he : ⌊M⌋₊ ≠ ⌊A⌋₊) : M = (⌊A⌋₊:ℝ)+1 := by
  have ht := (Nat.floor_mono hl).lt_of_ne (Ne.symm he)
  have hc : (⌊A⌋₊:ℝ)+1 ≤ ⌊M⌋₊ := by exact_mod_cast (show ⌊A⌋₊+1 ≤ ⌊M⌋₊ from ht)
  exact le_antisymm hh (hc.trans (Nat.floor_le hm))

theorem Gauge.agree (v : Gauge W φ m B M) (g : Gauge W φ m B A)
    (hf : Face (v.sample z) y i) (hz : Trajectory.Body.Safe β J M z)
    (hl : A ≤ M) (he : ⌊M⌋₊ = ⌊A⌋₊) :
    v.meter M z y = g.meter M z y :=
  (v.meter_read v hz hf le_rfl rfl).2.trans (g.meter_read v hz hf hl he).2.symm

theorem CrossingAt.price (h : CrossingAt W φ m B J R N L r)
    (v : Gauge W φ m B M) (g : Gauge W φ m B A)
    (hn : N ≤ A) (hl : A ≤ M) (hm : M ≤ L) (hh : M ≤ (⌊A⌋₊:ℝ)+1)
    (hz : CheckAt v z J R (-β*L) i) :
    |v.meter M z (-β*L) - g.meter M z (-β*L)| ≤ cost r N := by
  by_cases he : ⌊M⌋₊ = ⌊A⌋₊
  · rw [v.agree g hz.face hz.valid hl he,sub_self,abs_zero]
    exact mul_nonneg (by linarith only [r.size]) (Real.exp_pos _).le
  exact h.jump hn hl hm (floor_boundary hl hh v.pos.le he) v g z hz.valid hz.cap

theorem CrossingAt.measure (h : CrossingAt W φ m B J R N L r)
    (v : Gauge W φ m B M) (g : Gauge W φ m B A)
    (hn : N ≤ A) (hl : A ≤ M) (hm : M ≤ L) (hh : M ≤ (⌊A⌋₊:ℝ)+1)
    (hz : CheckAt v z J R (-β*L) i) :
    ∃ l, Face (v.sample z) (-β*L) l ∧
      |v.read z l (-β*L) - g.meter M z (-β*L)| ≤ cost r N := by
  obtain ⟨hf,he⟩ := v.meter_read v hz.valid hz.face le_rfl rfl
  exact ⟨_,hf,he ▸ h.price v g hn hl hm hh hz⟩

end Critical.Shield.Method.Vary
