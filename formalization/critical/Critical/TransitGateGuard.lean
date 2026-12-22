import Critical.TransitGateEntry
import Critical.TransitGateStage

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateGuardInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open MeanPath


variable {M N c R ζ T u U H : ℝ} {e : TailRange} {rates : Contact.Rates}
  {hn : 0 < (⌊i.length⌋₊:ℝ)} {w : Mesh s.setup M (micro (2+1) B i)}

theorem gate_height (hi : 1 ≤ i.length) (hM : i.stopLength 1 ≤ M)
    (hT : 4*(3/2*R) < T)
    (h : GateWindow W φ m B J R (i.stopLength 1))
    (ht : GateTip W φ m B J R (i.stopLength 1) i.length (Trajectory.Body.entry i c) ζ)
    (hd : GateFace W φ m B T (entrance W φ m B i hn w c)) :
    let a := entrance W φ m B i hn w c
    (∀ j ≤ w.k, ∀ t ∈ w.arc j, |heightAt a P j t| ≤ (3/2*R)*i.variance) ∧
    (GateLinks W φ m B i.length → M = i.stopLength 1 → |ζ-m.terminalRead P a| ≤ 1/4) := by
  intro a
  obtain ⟨hl,hu,_⟩ := gate_clock hi
  obtain ⟨g⟩ := h.have_gauges _ hl
  have ha : GateMate a (g.sample (Trajectory.Body.entry i c)) :=
    gate_entry g ht.safe.toInside (hu.trans (by linarith only [hM]))
  have hf : a.r.logPoint a.r.k = -d.s.β*M := final_radius a
  have hp := ht.finish h hi hl hT g ha (hf.le.trans (mul_le_mul_of_nonpos_left hM
    (neg_nonpos.mpr s.beta.le))) hd
  refine ⟨hp.1,fun hs he => hp.2 hs ?_⟩
  rw [hf,he]

/-- Close the comparison for all displacements by testing the physical
observable only in the open region before the first crossing. -/
theorem gate_hold (hg : GateStage W φ m B J R A H N r) (v : Gauge W φ m B N)
    (hD : v.Ridge J R A) {Y : ℝ → State} (hY : Continuous Y)
    (hU : 0 ≤ U)
    (hs : ∀ a : ℝ, |a| ≤ U → Trajectory.Body.Safe d.s.β J N (Y a))
    (h₀ : |v.stopped R A (Y 0)| ≤ R/3) (F : ℝ → ℝ)
    (hv : ∀ a : ℝ, |a| ≤ U → |F 0-F a| ≤ 1/2)
    (hc : ∀ a : ℝ, |a| ≤ U → |v.stopped R A (Y a)| ≤ 21/50*R →
      |v.mark (Y a)-F a| ≤ 1/4) :
    ∀ a : ℝ, |a| ≤ U → |v.mark (Y a)-F a| ≤ 1/4 := by
  intro a ha
  have hw := hg.works v
  have hz : |(0:ℝ)| ≤ U := by rwa [abs_zero]
  have h₁ := hc 0 hz (h₀.trans (by linarith only [hw.pos]))
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : |t*a| ≤ U := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans ha
  have hhold := Gauge.gate_unbroken hw hg.window.radius hD (fun _ hx => hg.clock v hx)
    (fun z hz => hg.window.charge v.pos (by linarith only [v.pos]) (hw.clock z hz))
    (f := fun t => Y (t*a)) (hY.comp (continuous_id.mul continuous_const)).continuousOn
    (fun t ht => hs _ (hu t ht)) (by simpa only [zero_mul] using h₀) (by
      intro t ht hs'
      simp only [zero_mul]
      have h₂ := hc _ (hu t ht) hs'
      linarith only [h₁,h₂,hv _ (hu t ht),abs_sub_le (v.mark (Y (t*a))) (F (t*a)) (v.mark (Y 0)),
        abs_sub_le (F (t*a)) (F 0) (v.mark (Y 0)),abs_sub_comm (F 0) (v.mark (Y 0)),
        abs_sub_comm (F 0) (F (t*a))])
  simp only [one_mul] at hhold
  exact hc a ha hhold

end Batch
end Critical.Shield.Method.Vary
