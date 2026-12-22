import Critical.TransitGateSensor
import Critical.TransitGateReturn
import Critical.TransitGateInterval

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGateRelayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {D' ζ V E : ℝ}

/-- The interval in which the pre-insertion reading is checked after
each change of logarithmic schedule. -/
def GateAt (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B R y ζ D M : ℝ) (x : State) : Prop :=
  ∀ v : Gauge W φ m B M, Through (v.sample x) P y R ∧ |v.meter M x y - ζ| ≤ D

structure GateRules (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L ζ D V : ℝ) (r : Rules) : Prop where
  short : 2*β ≤ 1
  radius : 80 ≤ R
  upper : L ≤ 2*N
  have_gauges : ∀ M ≥ N, Nonempty (Gauge W φ m.half B M)
  switches : Reset.IncomingFacts W φ m.half B J R N
  inward : ∀ {M : ℝ}, N ≤ M → M ≤ L → ∀ {z : State},
    Trajectory.Body.Safe (β/2) J M z → ∀ v : Gauge W φ m.half B M,
      ∃ S, Inward (v.sample z) P R S
  improve : ∀ {M : ℝ}, N ≤ M → M ≤ L → ∀ {z : State},
    Trajectory.Body.Safe (β/2) J M z → ∀ v : Gauge W φ m.half B M,
    Through (v.sample z) P (-β*N) R → |v.meter M z (-β*N) - ζ| ≤ D →
      Margin (v.sample z) P (-β*N) R
  rays : GateRays W φ m B J R N r
  speed : cost r N ≤ V
  change : ∀ M ≥ N, Real.exp (-((β/2)*M)/60) ≤ V

open Trajectory (direction LocalRay NearLip)

variable {U : ℝ} {a₀ : StripChain State (-U) (-K)}

/-- The observation time can be chosen independently of the two ends of
the original strip. Only the current arc must lie in the observation range. -/
structure GateArc (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N L V : ℝ)
    (p : StripChain State (-U) (-K)) (j : ℕ) : Prop where
  slot : ∃ n, Trajectory.Slot n (p.time j) (p.time (j+1))
  bottom : N ≤ -p.time (j+1)
  top : -p.time j ≤ L
  entry : U ≤ 2*(-p.time (j+1))
  speed : ∃ C ≤ V, ∀ {x : State} {t : ℝ}, p.time j < p.time (j+1) → t ∈ p.arc j →
    ∀ g : Gauge W φ m.half B (-p.time (j+1)),
    (∀ u ∈ p.arc j, Trajectory.Body.Safe (β/2) J (-u) (p.piece x j u)) →
    ∀ v : Gauge W φ m.half B (-t), Through (v.sample (p.piece x j t)) P (-β*N) R →
      NearLip (g.view (-β*N)) (p.frame x j t) ∧ LocalRay (g.view (-β*N)) (p.frame x j t)
        (direction ((p.field j).joint (p.frame x j t))) C

theorem GateArc.bounds (f : GateArc W φ m B J R N L V a₀ j) (ht : t ∈ a₀.arc j) :
    N ≤ -t ∧ -t ≤ L :=
  ⟨f.bottom.trans (neg_le_neg ht.2),(neg_le_neg ht.1).trans f.top⟩

namespace GateRules
variable (h : GateRules W φ m B J R N L ζ D' V r)
include h

theorem nonneg : 0 ≤ V := (Real.exp_pos _).le.trans (h.change N le_rfl)

theorem at_meter (hm : N ≤ M) (hL : M ≤ L) (hx : Trajectory.Body.Safe (β/2) J M x)
    (v : Gauge W φ m.half B M) :
    ∃ i, Face (v.sample x) (-β*N) i := by
  obtain ⟨i,hi⟩ := v.face hx (by linarith only [h.short]) (hL.trans h.upper)
    (by linarith only [hm])
  rw [show -(β/2)*(2*N) = -β*N by ring] at hi
  exact ⟨_,hi⟩

theorem early_time (hL : M ≤ L) : -β*N ≤ -(β/2)*M := by
  linarith only [mul_le_mul_of_nonneg_left (hL.trans h.upper) q.beta.le]

theorem arc (hf : r.Follows p) (hj : j < p.n) :
    GateArc W φ m B J R N L V p j := by
  obtain ⟨n,h₀,_⟩ := hf.2.2 _ hj
  refine ⟨⟨n,h₀⟩,at_stop hj,(StripChain.sizes hj (left_mem_Icc.mpr (p.le _))).2,
    h.upper.trans (mul_le_mul_of_nonneg_left (at_stop hj) (by norm_num)),cost r N,h.speed,?_⟩
  intro x t ht' ht
  exact h.rays.local_bound hf h.short h.upper hj ht' ht



theorem past_start (hf : GateArc W φ m B J R N L V a₀ j) (ht : a₀.time j < t) :
    -β*N < -(β/2)*(-t) := by
  have hh := (hf.bounds (left_mem_Icc.mpr (a₀.le _))).2
  exact (h.early_time hh).trans_lt (mul_lt_mul_of_neg_left (neg_lt_neg ht)
    (neg_neg_of_pos (half_pos q.beta)))

theorem data (hf : GateArc W φ m B J R N L V a₀ j) (x : State) :
    ArcData W φ m.half B 1 R (-β*N) (a₀.time j) (a₀.time (j+1)) (a₀.piece x j) := by
  obtain ⟨n,h₀⟩ := hf.slot
  exact ⟨a₀.continuous_time _ _,⟨n,h₀⟩,
    h.early_time (hf.bounds (left_mem_Icc.mpr (a₀.le _))).2,
    fun _ hM => h.have_gauges _ ((hf.bottom).trans hM),
    by linarith only [h.radius],zero_lt_one⟩

theorem travel (hf : GateArc W φ m B J R N L V a₀ j) (ht' : a₀.time j < a₀.time (j+1))
    (g : Gauge W φ m.half B (-a₀.time (j+1)))
    (hs : ∀ t ∈ a₀.arc j, Trajectory.Body.Safe (β/2) J (-t) (a₀.piece x j t))
    (ht : t ∈ a₀.arc j)
    (hu : ∀ u ∈ Icc t (a₀.time (j+1)),
      ∃ v : Gauge W φ m.half B (-u), Through (v.sample (a₀.piece x j u)) P (-β*N) R) :
    |g.meter (-t) (a₀.piece x j t) (-β*N) -
      g.meter (-a₀.time (j+1)) (a₀.node x (j+1)) (-β*N)| ≤ V*N := by
  have hsub : Icc t (a₀.time (j+1)) ⊆ a₀.arc j := Icc_subset_Icc ht.1 le_rfl
  obtain ⟨C,hC,hlocal⟩ := hf.speed
  have hh (u) (ht₁ : u ∈ Icc t (a₀.time (j+1))) :=
    hlocal ht' (hsub ht₁) g hs
      (hu u ht₁).choose (hu u ht₁).choose_spec
  have he := (a₀.transport x (F := g.view (-β*N)) (V := C) hsub
    (fun u h' => (hh u h').1) (fun u h' => (hh u (Ico_subset_Icc_self h')).2)).cost ht.2
  rw [dist_comm,Real.dist_eq] at he
  refine he.trans (mul_le_mul hC ?_ (sub_nonneg.mpr ht.2) h.nonneg)
  linarith only [hf.bottom,(hf.bounds ht).2,h.upper]

end GateRules
end Critical.Shield.Method.Vary

