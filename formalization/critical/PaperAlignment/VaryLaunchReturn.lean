import PaperAlignment.VaryLaunchCoarse
import PaperAlignment.VaryEndpointNoise

/-! A cutoff-independent displacement interval and its first dyadic
image under the moving matrix flow. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyEntranceReturnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Critical.Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {x : ℕ → VaryEndpoint.Frame} {u α : ℝ}

def FirstReturn {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (x : ℕ → VaryEndpoint.Frame) (α : ℝ) : Prop :=
  ∃ (c : ℕ → ℝ) (r : Rules) (M : ℝ), 0 < M ∧
    ∀ U : ℝ, 0 < U → ∀ᶠ n in atTop, ∀ a : ℝ, |a| ≤ U →
      let j := (x n).i.last-1
      let z := c n + (x n).i.width*a
      ∃ w : Record.Box, let p := w.point j 2 (by norm_num)
        Tuned r (atOrigin (x n)) (scale j) p ∧
        dist (lawHomeo.symm ((x n).law φ W z)) (lawHomeo.symm (p.law φ W)) ≤
          M*Real.exp (-α*scale j)

theorem first_return_of_stages
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hb : 0 < α) (ha : 20*α ≤ 1) (hl : LensWindow W φ m B J b.B α r)
    (hp : ∀ U : ℝ, 0 < U → ∀ᶠ n in atTop, ∀ {k} (p : Walk W m B (x n) b k),
        p.Control J A (|u|+1) r → p.Wide U A 1 ∧ p.Inspect U A J 1)
    (h : ∀ᶠ k in atTop, ∀ᶠ n in atTop, ∃ p : Walk W m B (x n) b k,
        p.Control J A (|u|+1) r) :
    FirstReturn φ W x α := by
  obtain ⟨C,hC,hR⟩ := hl
  have hd : 0 < C+33*r.K := by linarith only [hC,r.size]
  have hbound := RealAxis.eventual_resets (φ := φ) (W := Seed.copy W 0) hb ha hd
  obtain ⟨k,hk⟩ := h.exists
  have hc : ∀ n : ℕ, ∃ c : ℝ, (∃ p : Walk W m B (x n) b k, p.Control J A (|u|+1) r) →
      ∃ p : Walk W m B (x n) b k, p.Control J A (|u|+1) r ∧ c = (p.plan A).base := by
    intro n
    by_cases h : ∃ p : Walk W m B (x n) b k, p.Control J A (|u|+1) r
    · obtain ⟨p,hp⟩ := h
      exact ⟨_,fun _ => ⟨p,hp,rfl⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose c hc using hc
  refine ⟨c,r,_,hd,?_⟩
  intro U hu
  have ht : Tendsto (fun n => (x n).i.last-1) atTop atTop := by
    apply tendsto_atTop.2
    intro i
    filter_upwards [(last hw).eventually (eventually_ge_atTop (i+1))] with n hn
    omega
  filter_upwards [hk,hp U hu,hw.width b,(scale_tendsto.comp ht).eventually
    ((eventually_ge_atTop (1:ℝ)).and (hR.and hbound))] with n hn hi hwidth ⟨hs,hr,ht'⟩
  obtain ⟨p,hp,he⟩ := hc n hn
  intro a ha'
  dsimp only
  rw [he]
  have hw' := (hi p hp).1 a ha'
  exact hp.first_record (by have := hp.last; omega) hw'.1 hw'.2
    ((x n).inside (hwidth _ hw'.1)) hs hC hr ht'

end Critical.Shield.Method.Vary.MatrixStart
