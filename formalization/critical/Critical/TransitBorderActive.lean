import Critical.TransitBorderApproach
import Critical.RollingSwitch

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBorderActiveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}

open Critical.Shield.Reset
namespace Border


theorem active (g : Gauge W φ m B A) (v : Gauge W φ m B M) (x : Trajectory.Body)
    (u : Mesh q.setup M g.startTime)
    (hb : 2*β ≤ 1) (hr : 40 ≤ R) (hM : M = (⌊A⌋₊:ℝ)+1)
    (hw : ∀ l ≥ A, ∃ v : Gauge W φ m B l, v.Works J R)
    (hin : IncomingFacts W φ m B J R N) (hn : N ≤ A)
    (hx : Trajectory.Body.Safe β J M x)
    (hv : Through (v.sample x) P (-(2*β)*M) R) :
    ∀ j < Seed.View.cut u, Charge W (g.edgeCourse v x u) ⌊A⌋₊ j := by
  have hl := (Nat.lt_floor_add_one A).le.trans_eq hM.symm
  let t := -(2*β)*M
  have ht : t ≤ -β*M := by
    unfold t
    nlinarith only [q.beta,v.pos]
  have h₀ : u.logPoint 0 ≤ t := by
    rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]
    have he := Real.log_le_log (Real.sqrt_pos.mpr (u.pos 0))
      (Real.sqrt_le_sqrt (u.start.trans_le (g.border v x hl hM.le).top))
    rw [Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp] at he
    exact he.trans (by unfold t; nlinarith only [v.pos,hb])
  have h₁ : t ≤ u.logPoint u.k :=
    ht.trans_eq (final_radius (g.edgeCourse v x u)).symm
  have h₂ : t ≤ g.grid.logPoint g.grid.k :=
    (ht.trans (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le))).trans_eq
      (final_radius (g.fixedCourse v.pos x)).symm
  obtain ⟨he,hp⟩ := u.first_match g.grid rfl h₀ h₁ h₂
  have h₃ : g.grid.logPoint 0 ≤ t := by
    simpa [Mesh.logPoint,u.start,g.grid.start] using h₀
  obtain ⟨hk,hy⟩ := g.grid.first_spec h₃ h₂
  have hf : Face (g.rolling M x) t (Seed.View.cut u) := by
    change Face _ t (u.firstFace t)
    rw [he]
    exact ⟨hk,hy⟩
  have hc := switch_prefix (g := g) (v := v) hin hn hM hx ht hr hv hf.bound
  have hq := left g hM hw hx ht hf
    (hc.strict (by linarith only [hr]) (le_refl (6*R)))
  rw [← g.fixed_rolling hl] at hq
  have hs := g.edge_sync v x u
  have hsync : Sync (g.edgeCourse v x u) (g.fixedCourse v.pos x) :=
    ⟨hs.input.symm,hs.start.symm,hs.symbol.symm,
      fun i hi => (hs.phase i (fun l h => (hi l h).symm)).symm⟩
  exact fun j hj => transfer hsync rfl (fun l h => hp _ (h.trans hj)) (hq j hj)

end Border
end Critical.Shield.Method.Vary
