import PaperAlignment.CrudeSeparation
import Critical.OriginVelocityInsert

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance physicalReachFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem velocity_reach (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) :
    Room.Reach s j (h.jet v s.surface j z) := by
  intro x y r f g hf hg hd
  let R := Real.sqrt (s.grid.t (j+1))
  have hh (i : ℕ) (hi : i ≤ j) :
      Inside (h.jet v s.surface i z f) x (r+R) := by
    induction i with
    | zero =>
      let u := v.2.1.1 • (1:Field) - h.rawJet v s.surface z
      change Inside (torusMultiplication u f) x (r+R)
      apply Inside.mono (R:=r) _ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      filter_upwards [hf,torusMultiplication_coe u f] with p hp hh hu
      rw [hh,hp hu,mul_zero]
    | succ i ih =>
      let Q := h.maskRate i z v (h.jet v s.surface i z)
      have hh := (insert_support s i Q hf).1
      have hm := Real.sqrt_le_sqrt (s.grid.increasing (hi.trans (Nat.le_succ j)) hj)
      exact (ih (Nat.le_of_succ_le hi)).add (hh.mono (add_le_add_left hm _))
  exact (hh j le_rfl).disjoint hg hd

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem basis_reach (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) :
    Room.Reach s j (h.tangentJet j z v) := by
  let S : Submodule ℝ Input := {
    carrier := {u | Room.Reach s j (h.tangentJet j z u)}
    zero_mem' := by
      change Room.Reach s j (h.tangentJet j z 0)
      rw [map_zero]
      intro x y r f g hf hg hd
      simp
    add_mem' := by
      intro u v hu hv
      change Room.Reach s j (h.tangentJet j z u) at hu
      change Room.Reach s j (h.tangentJet j z v) at hv
      change Room.Reach s j (h.tangentJet j z (u+v))
      intro x y r f g hf hg hd
      rw [map_add,ContinuousLinearMap.add_apply,inner_add_left,hu hf hg hd,hv hf hg hd,add_zero]
    smul_mem' := by
      intro c u hu
      change Room.Reach s j (h.tangentJet j z u) at hu
      change Room.Reach s j (h.tangentJet j z (c • u))
      intro x y r f g hf hg hd
      rw [map_smul,ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_left,hu hf hg hd,mul_zero] }
  let b := Module.finBasis ℝ Input
  have hh : Submodule.span ℝ (Set.range b) ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change Room.Reach s j (onBasis b (fun u => h.jet u s.surface j) z (b i))
    rw [show onBasis b (fun u => h.jet u s.surface j) z (b i) = h.jet (b i) s.surface j z by simp [onBasis]]
    exact velocity_reach h hj z (b i)
  rw [b.span_eq] at hh
  have hv : v ∈ S := hh (by trivial : v ∈ (⊤ : Submodule ℝ Input))
  exact @hv

theorem global_reach (hk : k ≤ endIndex) (X : TangentV) (hj : j < s.grid.k) :
    ∀ᵐ z ∂ν₀, Room.Reach s j
      ((h₀).tangentJet j z (forward (r₀) w.2.1.2.1 X) - d.U hk X j z) := by
  let i := s.grid.firstFace (-Critical.Budget.a*A)
  filter_upwards [(h₀).reach_noise (coord (i+1)) hj] with z hz
  have h₁ : Room.Reach s j ((h₀).tangentJet j z (forward (r₀) w.2.1.2.1 X)) :=
    basis_reach (h₀) hj z (forward (r₀) w.2.1.2.1 X)
  let v := (d.motion hk X).perturb.average volume z
  have h₂ : Room.Reach s j ((d.motion hk X).response j z) := hz v
  intro x y r f g hf hg hd
  rw [ContinuousLinearMap.sub_apply,inner_sub_left,h₁ hf hg hd]
  change 0 - ⟪(Shot.factor A (r₀) w.2.1.2.1 X • (d.motion hk X).response j z) f,g⟫_ℂ = 0
  rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_left,h₂ hf hg hd,mul_zero,sub_zero]

theorem distant_row_global (hk : k ≤ endIndex) (hj : j < s.grid.k)
    (ht : t ∈ s.grid.arc j) (x : PT) (h : d.Higher X p H c) (hp : p ≠ 0)
    {r E L : ℝ} (hh : SlotSize ((h₀).contact hj.le ht) r L E)
    (hr : Real.exp t ≤ r) (hd : 32769*r < dist x.1 x.2)
    (hH : 0 < H) :
    Capped ν₀ p (d.rowEntry hk X hj.le ht x)
      (4096*L^11*Real.sqrt E*(4*(Real.exp (c*A)*H))) := by
  let V := forward (r₀) w.2.1.2.1 X
  let T := fun z => (h₀).tangentJet j z V - d.U hk X j z
  let R := Real.exp (c*A)*H
  have hR : 0 < R := mul_pos (Real.exp_pos _) hH
  have hv : ‖kinetic V.2.1‖ ≤ R := (norm_snd_le V.2.1.2).trans
    ((norm_snd_le V.2.1).trans ((norm_fst_le V.2).trans ((norm_snd_le V).trans h.1)))
  have hb : Capped ν₀ p (fun _ => R+‖kinetic V.2.1‖) (R+R) := by
    refine (Bound.constant ?_).capped
    rw [Real.norm_of_nonneg (by positivity)]
    exact add_le_add le_rfl hv
  have hu : Capped ν₀ p T (R+R) := (h.2.1 j hj.le).sub (h.2.2 hk j hj.le) hp
  have hu' : Capped ν₀ p (fun z => ‖T z‖) (R+R) :=
    hu.major (.of_forall fun _ => (Real.norm_of_nonneg (norm_nonneg _)).le)
  have hc : Capped ν₀ p (fun z => R+‖kinetic V.2.1‖+‖T z‖) (4*R) :=
    (hb.add hu' hp).mono (by linarith)
  have hr' := hh.large
  have hz := d.global_reach hk X hj
  refine hc.weighted (by positivity) ?_
  filter_upwards [hz] with z hT
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ R+‖kinetic V.2.1‖+‖T z‖)]
  refine hh.report_west V.2.1 (T z) hR hd ?_
  intro u v hu hv
  rw [←inner_conj_symm]
  have he : r+Real.sqrt (s.grid.t (j+1))+r < dist x.2 x.1 := by
    rw [dist_comm]
    linarith only [hd,hr,hh.pos,separation_size s hj ht]
  rw [hT hv hu he,map_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary


