import PaperAlignment.FixedMatrix

/-! Marginals on the original white noise space with the reference
held fixed, including away from the diagonal. -/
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


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

include h in
theorem matrix_law (ha : A ≤ -w.1) (hb : Allows β w b) (k : Grid 4) :
    IdentDistrib (p.atMatrix b k w) (ordinary (g.frozenSample (-w.1) w.2.1 y)
      t₀ (kinetic b) k) ν₀ (supply P) := by
  let i := h.data.i
  let j := g.grid.firstFace y
  let T := m.data W φ i g.grid j
  let hn := g.rolling_good.2.1.1
  let a := Readout.reference h.data
  let sample := m.startAt i g.grid B h.data.c h.data.kinetic a hn j j
  let c := h.full_view p.bound p.arc
  have he (z : Space Ω) : sample.A (T z) = c.b.A z :=
    m.same_start W φ i g.grid B h.data.c h.data.kinetic a hn j j le_rfl z
  have hl : g.frozenSample (-w.1) w.2.1 y = c.b := by
    rw [frozenSample,← g.fixed_rolling ha]
    rfl
  have hs : Secure c.b t₀ (kinetic w.2.1) (t₀/β) := by
    have hh := (frozen_data c (room_small h).le (p.mode_symbol h)).1
    change Secure c.b (radiusTime (- -y)) _ (radiusTime (- -y)/β) at hh
    rwa [neg_neg] at hh
  have hu := hb.transfer q.beta hs
  let x := kinetic b
  obtain ⟨R,hR,hr⟩ := tape_inverse (T:=T) sample (screen t₀ x) (reaction c.b t₀ x)
    (fun z => by rw [he]; exact (hu.solve z).1)
  let F (t : Set.range T) := Meter.diagonal (e k) (refSum t₀ x k) (R t)
  have hm : Measurable F := by
    have hp := Complex.continuous_re.measurable.comp
      ((innerSL ℂ (e k)).measurable.comp (hR.apply_continuousLinearMap (e k)))
    exact (measurable_const.mul hp).sub measurable_const
  have hf (z : Space Ω) : F (Set.rangeFactorization T z) = ordinary c.b t₀ x k z := by
    unfold F
    rw [hr]
    rfl
  have h₁ : F ∘ (Set.rangeFactorization T ∘ restore W) = p.atMatrix b k w := by
    funext z
    rw [p.atMatrix_eq h,Function.comp_apply,Function.comp_apply,hf]
    rfl
  have h₂ : F ∘ Set.rangeFactorization T = ordinary c.b t₀ (kinetic b) k :=
    funext hf
  rw [hl,← h₁,← h₂]
  exact (image_law (m.data_measurable W φ i g.grid j) (restore_measurable W)
    (m.restore_law W φ i g.grid j)).comp hm

include h in
theorem atMatrix_bound (hb : Allows β w b) (k : Grid 4) (z : ℕ → Ω) :
    |p.atMatrix b k w z| ≤ (refSum t₀ (kinetic b) k)^2 * (2*(t₀/β)) +
        |refSum t₀ (kinetic b) k| := by
  rw [p.atMatrix_eq h,ordinary,Meter.diagonal]
  refine (abs_sub ..).trans (add_le_add ?_ le_rfl)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((entry_le _ ((torusOperatorMode_orthonormal 1).norm_eq_one _) _).trans
    (((p.secure_read h hb).solve z).2)) (sq_nonneg _)

include h in
theorem atMatrix_lp (hb : Allows β w b) (k : Grid 4) :
    MemLp (p.atMatrix b k w) 2 ν₀ :=
  MemLp.of_bound (p.atMatrix_meas h hb k).aestronglyMeasurable _
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact p.atMatrix_bound h hb k z)

end Shot
end Gauge
end Critical.Shield.Method.Vary
