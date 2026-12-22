import Critical.MeterRules
import Critical.AlarmHalfRepeat
import Critical.RollingFollow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateSensorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Trajectory (direction stateBox LocalRay NearLip)
local notation "Input" => ℝ × State × State

/-- The extra observation is a single fixed radius on the extended mesh.
It is queried only after the cap has been checked at the current state. -/
def GateRays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ n : ℕ, ∀ {A : ℝ} (g : Gauge W φ m.half B A), ⌊A⌋₊ = n → N ≤ A →
    ∀ w : Input, A ≤ -w.1 → Site W φ m.half B J R N (2*N) n w →
      NearLip (g.view (-β*N)) w ∧ w ∈ r.domain N n ∧
        ∀ d ∈ (r.tests N n).good w, LocalRay (g.view (-β*N)) w (direction d) (cost r N)

theorem gate_rays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) :
    ∀ᶠ N in atTop, ∀ r : Rules, GateRays W φ m B J R N
      (observe W φ m B J R (observe W φ m.half B J R r)) := by
  filter_upwards [meter_regular W φ m.half B J R] with N h
  intro r n A g he ha w hw hs
  rw [show -β*N = -(β/2)*(2*N) by ring]
  exact ⟨h g he ha w hw hs,hs.range,fun _ hd => (views_good.mp
    (views_good.mp hd).1).2 g he ha hw hs⟩

theorem GateRays.local_bound (o : GateRays W φ m B J R N r)
    (hf : r.Follows p) (hb : 2*β ≤ 1) (hl : L ≤ 2*N)
    (hj : j < p.n) (ht' : p.time j < p.time (j+1)) (ht : t ∈ p.arc j)
    (g : Gauge W φ m.half B (-p.time (j+1)))
    (hs : ∀ t ∈ p.arc j, Trajectory.Body.Safe (β/2) J (-t) (p.piece x j t))
    (v : Gauge W φ m.half B (-t))
    (hv : Through (v.sample (p.piece x j t)) P (-β*N) R) :
    NearLip (g.view (-β*N)) (p.frame x j t) ∧ LocalRay (g.view (-β*N)) (p.frame x j t)
      (direction ((p.field j).joint (p.frame x j t))) (cost r N) := by
  obtain ⟨n,h,_,hw,hk⟩ := hf.2.2 _ hj
  obtain ⟨ht₀,hp,hm⟩ := h.box ht
  obtain ⟨_,ha,hb'⟩ := h.box (left_mem_Icc.mpr (p.le _))
  have h₀ := (hs _ (left_mem_Icc.mpr (p.le _))).toInside
  rw [p.left] at h₀
  obtain ⟨h₁,h₂⟩ := StripChain.sizes hj ht
  have he : -(β/2)*(2*N) = -β*N := by ring
  obtain ⟨l,hface⟩ := v.face (hs t ht) (by linarith only [hb]) (h₂.trans hl)
    (by linarith only [h₁])
  have hh : Site W φ m.half B J R N (2*N) n (p.frame x j t) :=
    ⟨⟨ht₀,(hs t ht).toInside.size hp hm,h₀.size ha hb'⟩,
      h₁,h₂.trans hl,le_rfl,hk _ _ ht,v,l,hs t ht,he.symm ▸ hv,hface⟩
  obtain ⟨hi,hz,hd⟩ := o n g (slot_index h ht') (at_stop hj) _ (neg_le_neg ht.2) hh
  exact ⟨hi,hd _ (hw _ hz)⟩

end Critical.Shield.Method.Vary

