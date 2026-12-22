import PaperAlignment.PowerSmallEntry
import Critical.OriginFieldCore
import PaperAlignment.EarlierFocusedSupport

/-! Real mask, derivative and dimensionless kernel events on the entire observed prefix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedTriggerUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces

open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y

variable {κ G Y m₀ D : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
local notation "dir" => Directions (last+1)
local notation "π₀" => coord (last+1)

open Alarm.OffBall Alarm.Selection Shot

variable {K₀ : ℝ}

variable {x : UnitTorus} {z z' : ℕ → Ω} {H I : Finset ℕ}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))

variable {F c ξ U₀ : ℝ} {d}

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}

open Alarm.OffBall.Source
private def jumpExactTrust (m : Method q.setup) (P : ProbabilityMeasure Ω) (ρ : Cutoff)
    (x τ : ℝ) (a : RealAxis.HeatSymbol) (b : Sample (Space Ω)) {t : ℝ} (ht : 0 < t) :=
  let w := Real.sqrt t
  let tile := (Seed.cover (Real.sqrt_pos.mpr ht)).some
  ∀ u : Fin tile.n, (law P : Measure (Space Ω)).real
    {ω | ∃ y, dist y (tile.center u) ≤ 2*w ∧
      (m.H-2 ≤ (m.probes w).run b a t (m.C*⌊ρ.length⌋₊*w) ω y ∨
        Screen.rayleigh a (Screen.form (b.A ω)) t (testing (m.width.B*w) y) ≤ 7*(10*q.setup.δ))}
    ≤ Seed.deviation ρ x τ t


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem jump_trust {a b : Course (Space Ω) m}
    (hs : Sync a b) (hx : a.x = b.x) {j : ℕ}
    (ht : ∀ l ≤ j+1, a.r.t l = b.r.t l)
    (hu : b.trusted (supply P) j) : a.trusted (supply P) j := by
  change jumpExactTrust m P a.i a.x a.τ a.a (a.pre j) (a.r.pos (j+1))
  have he := hs.phase j (fun l hl => ht l (hl.trans (Nat.le_succ j)))
  have hb (τ t : ℝ) (hp : 0 < t) (he : τ = b.τ) (ht : t = b.r.t (j+1)) :
      jumpExactTrust m P b.i b.x τ b.a (b.pre j) hp := by
    subst τ t
    exact hu
  rw [hs.input,hx,hs.symbol,he]
  exact hb _ _ _ hs.start (ht _ le_rfl)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem jump_activation_end (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A}
      {w : Input} (h : s.Room w), -w.1 = A → Trajectory.Body.Safe β (2*J) A w.2.1 →
      Through (s.sample w.2.1) P (-β*A) (2*R) → h.Activation s.grid.k (Real.exp (-β*A)) := by
  obtain ⟨l,hr⟩ := (all_inward W φ m 2 (by norm_num) d hh hb hδ hu hT).exists
  have ht' : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht'.eventually hr] with R hr
  filter_upwards [ht'.eventually hr] with J hr
  let V := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [hr,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (20*V/β)]
    with A hu h₁ h₂ s w h hw hs hc
  subst A
  let a := s.sample w.2.1
  have ha : a.i.length = -w.1 := s.at_length _
  have hw := hu a ha (s.valid hs)
  have heq : s.grid.k = a.r.k := (s.mesh_indices w.2.1).1
  have ht : s.grid.t = a.r.t := (s.mesh_indices w.2.1).2
  have hx : Face a (-β*(-w.1)) a.r.k := by
    refine ⟨le_rfl,?_⟩
    rw [← show a.r.logPoint a.r.k = -β*(-w.1) from final_radius a]
    exact a.r.arc_left _
  have hcap := (hc.near (by linarith only [hw.large]) hw.gap hx).1
  have hpr := hw.reliable.2 _ hx.bound hcap
  have hv : V ≤ β*(-w.1)/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm V,mul_comm β]
    exact (div_le_iff₀ q.beta).mp h₂
  have h₃ : -w.1 ≤ (⌊-w.1⌋₊:ℝ)+1 := (Nat.lt_floor_add_one _).le
  refine h.earlier_safe (J:=J) ⟨le_rfl,h₃,hs⟩ h₁ hv rfl le_rfl ?_
  intro j hj
  exact jump_trust (h.sync_course (v:=s) le_rfl rfl) rfl
    (fun t _ => congrFun ht t) (hpr _ (hj.trans_eq heq))

def JumpTrigger (d : Board s w N θ M) (e : s.Shot y) (S : Set (ℕ → Ω)) :=
  (∃ p : PT, S = {z | A^(-1/8:ℝ) < entrySize (d.room.self_of_nhds.contact e.bound e.arc) p (Real.exp y) z}) ∨
  (∃ j < s.grid.k, ∃ i : Fin (s.grid.tiles j).n, S = d.room.self_of_nhds.alarmCell j i)

theorem jump_inverse (D : ℕ) (hA : 1 ≤ A) :
    Real.exp (-greenRate D A*A) ≤ ((A^D)⁻¹)^128 := by
  have ha := zero_lt_one.trans_le hA
  have he : greenRate D A*A = 1+128*((D+36:ℕ):ℝ)*Real.log A := div_mul_cancel₀ _ ha.ne'
  rw [neg_mul,he]
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_of_eq
    (show Real.exp ((↑(128:ℕ):ℝ)*(-((D:ℝ)*Real.log A))) = ((A^D)⁻¹)^128 by
      rw [Real.exp_nat_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log ha]))
  push_cast
  linarith only [Real.log_nonneg hA]

theorem jump_trigger_estimate
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (family : Family m)
    (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ D : ℕ, ∀ᶠ N in atTop,
      ∀ {A θ M C : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x →
      Through (s.sample x) P (-β*A) (2*R) →
      ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (e : s.Shot y) {S : Set (ℕ → Ω)}, d.JumpTrigger e S →
        MeasurableSet S ∧ (ν₀).real S ≤ ((A^D)⁻¹)^128 := by
  have hT := FixedMass.talenti_sharp_sobolev_four
  have ht' : Tendsto (fun r : ℝ => 2*r) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [jump_activation_end (W:=W) (φ:=φ) family hh hb hδ hβ hT,
    eventually_gt_atTop (0:ℝ)] with R ha hR
  filter_upwards [ha,ht'.eventually (turn_cold W φ m hb family hT hh hδ hβ
    (by positivity : 0 < 2*R))] with J ha ht
  obtain ⟨C,hC,ht⟩ := ht
  intro D
  obtain ⟨N₀,h₀'⟩ := eventually_atTop.1 (ha.and (ht.and
    ((Room.entry_price (β:=β) (μ:=ν₀) D hC.le).and ((green_rate_zero D).eventually (ge_mem_nhds q.beta)))))
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hN hN' hlog
  intro A θ M C' x s d hr hx hrun k hk y hl hu e S hS
  have hA := hN'.trans d.fit.low
  obtain ⟨ha,ht,hg,hd⟩ := h₀' A (hN.trans d.fit.low)
  let h := d.room.self_of_nhds
  rcases hS with ⟨p,rfl⟩ | ⟨j,hj,i,rfl⟩
  · have hi := (d.earlier_shot_horizon e hβ hk hl hu).2.2
    have hy := Real.exp_le_exp.mp
      ((d.origin_radius_lower hlog).trans ((d.fit.site_le hr (Nat.zero_le k) hk.le).trans hl))
    have ht' := ((Real.le_log_iff_exp_le (d.fit.pos hk)).mpr hu).trans (d.radius_upper hk)
    have hβ' : y < -β*A := by
      linarith only [ht',mul_le_mul_of_nonneg_right hβ s.pos.le,s.pos]
    have hn := Nat.mul_pos (by decide : 0 < 2) (Green.orderAt_pos s.pos)
    have hz := hg (Real.exp_pos y) (h.contact e.bound e.arc) p (ht h hx hrun hi e.arc hy hβ' _ hn p)
    refine ⟨measurableSet_lt measurable_const (Room.entry_meas _ _ _),?_⟩
    refine (measureReal_mono ?_).trans (hz.trans
      ((div_le_self (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 8)).trans (jump_inverse D hA)))
    intro z hz
    exact lt_of_le_of_lt (half_le_self (by have := s.pos;positivity : 0 ≤ A^(-1/8:ℝ))) hz
  have he : (ν₀).real (h.alarmCell j i) ≤ Real.exp (-β*A) := by
    rw [Room.alarmCell,m.readMask_real]
    exact ha h (neg_neg A) hx hrun j hj i
  exact ⟨h.occupied_meas j i,he.trans ((Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hd) s.pos.le)).trans (jump_inverse D hA))⟩

#print axioms jump_trigger_estimate

end Board
end Gauge
end Critical.Shield.Method.Vary