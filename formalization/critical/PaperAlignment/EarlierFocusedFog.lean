import PaperAlignment.EarlierFocusedMist

/-! Pay the far tail for every deterministic candidate before selecting the common restart. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedFogUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable {hk : k < endIndex} {ν : ℝ}

def JumpMistPaid (d : Board s w N θ M) (y : ℝ) (hk : k < endIndex)
    (X : TangentV) (ν : ℝ) (n : ℕ) (Z : ℝ) :=
  ∃ V : (ℕ → Ω) → ℝ, Bound ν₀ 128 V (((2*(2*n)+1:ℕ):ℝ)*Z) ∧
    ∀ᵐ z ∂ν₀, z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ j : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower ν) k j
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk.le
      d.jumpMist y hi X z ≤ ‖V z‖ * Real.exp (-A)

theorem jump_mist_all (d : Board s w N θ M) (hk : k < endIndex)
    (X : TangentV) (e : s.Shot y) (hr : Regime C N θ)
    (ho : ∀ i, ∀ hi : i ≤ endIndex, Room.WindowResponse d.room.self_of_nhds
      (d.motion hi X).response (d.motion hi X).off)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (h : d.ThermalReserve 256) {H₁ : ℝ} (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ H₁)
    (hA : 10 ≤ A) (hn : 4*q.setup.loss.K ≤ A) (hN : 100 ≤ Real.log N)
    (hδ : 20*(historyExponent m+82)/earlierDecay q ≤ A) :
    d.JumpMistPaid y hk X ν n (d.paperMajor X H₁ k) := by
  let I := Fin (2*(2*n)+1)
  have hi (j : I) : candidate θ (chosenPower ν) k j ≤ endIndex :=
    (candidate_le (p := chosenPower ν) (θ := θ) (k := k) j.val).trans hk.le
  have hh (j : I) := d.jump_mist_one (hi j) X e hr (ho _ (hi j))
    ((d.level_le hk.le (candidate_le _) hr).trans (d.shot_between hk hl hu).2.1)
    h hv hA hn hδ
  choose T hT ht using hh
  have hb := Bound.uniform_sum (T:=fun j z => ‖T j z‖) (by decide)
    Finset.univ (fun j _ => (hT j).norm)
  have hm := hb.scale (Real.exp A)
  rw [Finset.card_univ,show Fintype.card I = 2*(2*n)+1 from Fintype.card_fin _,
    Real.norm_of_nonneg (Real.exp_pos _ ).le,mul_left_comm (Real.exp A),←mul_assoc (Real.exp A),
    ←Real.exp_add,show A + -2*A = -A by ring] at hm
  refine ⟨_,hm.mono (mul_le_mul_of_nonneg_left
    (d.floor_le_paperMajor hk.le X ((norm_nonneg _).trans hv) hN) (by positivity)),?_⟩
  filter_upwards [ae_all_iff.mpr ht] with z hz hs j
  have ht₀ := (hz j hs).trans ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm)
  refine ht₀.trans ((Finset.single_le_sum (f:=fun i => ‖T i z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans ?_)
  dsimp only
  rw [smul_eq_mul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm (Real.exp A),
    mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  exact (le_abs_self _).trans_eq (Real.norm_eq_abs _).symm

theorem jump_mist_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hh : 103 < m.H)
    (B M θ ν : ℝ) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ {A C y J : ℝ} {x₀ : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x₀,0) N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (X : TangentV) (_e : s.Shot y) {H : ℝ},
      ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
      d.JumpMistPaid y hk X ν n (d.paperMajor X H k) := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (Room.RawMotion.window_response W φ m B)
  filter_upwards [reserve_even (by decide : 0 < 128) W φ m B hh,
    eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (10:ℝ),
    eventually_ge_atTop (4*q.setup.loss.K),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ)),
    eventually_ge_atTop (20*(historyExponent m+82)/earlierDecay q)] with N h₃ h₄ h₅ h₆ h₇ h₈ h₉
  intro A C y J x₀ s d k hk hr hx hl hu X e H hX
  have hw : A/2 ≤ - -A := (half_le_self s.pos.le).trans_eq (neg_neg A).symm
  have hv : ‖x₀.2.1‖ ≤ 1 := by
    have hg := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg]
    have hh : x₀.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hε : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
      let r := d.room.self_of_nhds
      have hu' : r.data.i.ε = Real.exp (-(-(-A))) := record_scale r.pos x₀
      rw [hu',Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
      linarith only [d.fit.low,h₅,hw,Real.add_one_le_exp (- -A)]
  exact d.jump_mist_all hk X e hr (fun i hi =>
    hT A (h₄.trans d.fit.low) d.room.self_of_nhds d.room hε (d.motion hi X)) hl hu
    (h₃ d hw hv) hX (h₆.trans d.fit.low) (h₇.trans d.fit.low) h₈ (h₉.trans d.fit.low)

end Board
end Gauge
end Critical.Shield.Method.Vary