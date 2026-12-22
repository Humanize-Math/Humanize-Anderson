import Critical.TransitGateRange
import Critical.TransitGateNode

/-! The two pieces of the first strip use different observation times.
The extension at an integral observation length stays within the
current unit slot on the half mesh. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateSightInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {H V : ℝ}

def GateSight (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop :=
  ∀ n : ℕ, ∀ {A : ℝ} (g : Gauge W φ m.half B A), ⌊A⌋₊ = n → N ≤ A →
    ∀ w : Input, A ≤ -w.1 → -w.1 ≤ 2*N →
    ∀ M, M ≤ (4/3)*N → Site W φ m.half B J R (max N (n:ℝ)) (2*M) n w →
      NearLip (g.view (-β*M)) w ∧ w ∈ r.domain N n ∧
        ∀ d ∈ (r.tests N n).good w, LocalRay (g.view (-β*M)) w (direction d) (cost r N)

theorem GateSight.arc (o : GateSight W φ m B J R N r)
    (hf : r.Follows p) (hb : 2*β ≤ 1) (hl : L ≤ 2*N)
    (hj : j < p.n) (hspeed : cost r N ≤ V)
    (hm : M ≤ -p.time (j+1)) (hM : M ≤ (4/3)*N)
    (hu : -p.time j ≤ H) (hH : H ≤ 2*M)
    (hfix : M ≤ N ∨ ∃ b : ℕ, M = b) :
    GateArc W φ m B J R M H V p j := by
  obtain ⟨n,h,_,hw,hk⟩ := hf.2.2 _ hj
  refine ⟨⟨n,h⟩,hm,hu,hl.trans (mul_le_mul_of_nonneg_left (at_stop hj) (by norm_num)),
    cost r N,hspeed,?_⟩
  intro x t ht' ht g hs v hv
  obtain ⟨ht₀,hp,hm'⟩ := h.box ht
  obtain ⟨_,ha,hb'⟩ := h.box (left_mem_Icc.mpr (p.le _))
  have h₀ := (hs _ (left_mem_Icc.mpr (p.le _))).toInside
  rw [p.left] at h₀
  obtain ⟨h₁,h₂⟩ := StripChain.sizes hj ht
  have he : -(β/2)*(2*M) = -β*M := by ring
  have hstart := (neg_le_neg ht.1).trans (hu.trans hH)
  have hstop := hm.trans (neg_le_neg ht.2)
  obtain ⟨l,hface⟩ := v.face (hs t ht) (by linarith only [hb]) hstart
    (by linarith only [hstop])
  have hi := slot_index h ht'
  have hg : (n:ℝ) ≤ -p.time (j+1) := hi ▸ Nat.floor_le g.pos.le
  have hmax : M ≤ max N (n:ℝ) := by
    rcases hfix with h₁'|⟨b,hb''⟩
    · exact h₁'.trans (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    rw [hb'',← hi]
    exact_mod_cast (Nat.le_floor (hb''.ge.trans hm))
  have hh : Site W φ m.half B J R (max N (n:ℝ)) (2*M) n (p.frame x j t) :=
    ⟨⟨ht₀,(hs t ht).toInside.size hp hm',h₀.size ha hb'⟩,
      max_le h₁ (hg.trans (neg_le_neg ht.2)),hstart,
      mul_le_mul_of_nonneg_left hmax (by norm_num),hk _ _ ht,v,l,hs t ht,he.symm ▸ hv,hface⟩
  obtain ⟨hi',hz,hd⟩ := o n g hi (at_stop hj) _ (neg_le_neg ht.2) (h₂.trans hl) M hM hh
  exact ⟨hi',hd _ (hw _ hz)⟩

end Critical.Shield.Method.Vary
