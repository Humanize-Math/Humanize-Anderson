import Critical.SpatialRestartGross
import Critical.TangentThermalPrechoice
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartBundledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 500000
set_option Elab.async false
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


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance spatialRestartBundledSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartBundledBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartBundledVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

local notation "Rk" => A^2*rad k
variable {d} {x : UnitTorus} {z : ℕ → Ω}
namespace Clearing

private theorem bundle_cost {x q₁ σ A r : ℝ} (ha : 3 ≤ A) (hs : 0 < σ)
    (hx : x ≤ Real.exp (8*A)*σ) (hr : 0 ≤ r) (hq : q₁ ≤ Real.exp A) :
    σ⁻¹*(x+Real.exp ((r+43)*A)*σ+q₁*(Real.exp ((r+43)*A)*σ)) ≤
      Real.exp ((r+45)*A) := by
  let B := Real.exp ((r+43)*A)*σ
  have hB : 0 ≤ B := by unfold B; positivity
  have hh : x ≤ B := hx.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by nlinarith only [hr,ha])) hs.le)
  rw [inv_mul_le_iff₀ hs]
  refine (add_le_add (add_le_add hh le_rfl) (mul_le_mul_of_nonneg_right hq hB)).trans ?_
  have h₂ : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  rw [←two_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₂ hB) le_rfl).trans ?_
  rw [←two_mul]
  refine (mul_le_mul_of_nonneg_right h₂ (mul_nonneg (Real.exp_pos _).le hB)).trans_eq ?_
  unfold B
  rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
  ring_nf

theorem bundled {hk : k ≤ endIndex} {hi : i ≤ k} (b : d.Clearing hk hi)
    (hr : d.ThermalReserve 256) (X : TangentV)
    (hf : 4/β^2 ≤ Real.exp A) (hN : 100*Real.log 2 ≤ Real.log N)
    (hg : (s.grid.k:ℝ) ≤ Real.exp A) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 256 Z (Real.exp ((historyExponent m+45)*A)) ∧
      ∀ᵐ z ∂ν₀, b.RawAt X z (scaling w A (r₀) X * ‖Z z‖) := by
  classical
  let σ := scaling w A (r₀) X
  let v := forward (r₀) w.2.1.2.1 X
  let I := Finset.range s.grid.k
  have hs : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  obtain ⟨⟨Y,hY,hy⟩,hp⟩ := b.gross hr X hf hN
  choose! T hT ht using hp
  have hh := Bound.uniform_sum (T:=fun j z => ‖T j z‖) (by decide : (256:ℕ) ≠ 0)
    I (fun j hj => (hT j (Finset.mem_range.mp hj).le).norm)
  have hc : Bound ν₀ 256 (fun _ => ‖v‖) ‖v‖ := Bound.constant (by simp)
  have hb := ((hc.add hY.norm (by decide)).add hh (by decide)).scale σ⁻¹
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le),show I.card = s.grid.k from Finset.card_range _] at hb
  refine ⟨_,hb.mono (bundle_cost (by linarith only [s.large]) hs (velocity_norm
    (w:=w) (N:=N) (A:=A) (θ:=θ) X) (historyExponent_nonneg _) hg),?_⟩
  have ht' : ∀ᵐ z ∂ν₀, ∀ j ∈ I, ‖d.supplied X (hi.trans hk) j z‖ ≤ T j z :=
    (ae_ball_iff I.countable_toSet).mpr fun j hj => ht j (Finset.mem_range.mp hj).le
  filter_upwards [hy,ht'] with z hz hz'
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  have ht₀ := Finset.sum_nonneg (s:=I) fun j _ => norm_nonneg (T j z)
  have hh₀ : ‖v‖ + ‖Y z‖ + (∑ j ∈ I, ‖T j z‖) ≤
      σ * ‖σ⁻¹ • (‖v‖ + ‖Y z‖ + (∑ j ∈ I, ‖T j z‖))‖ := by
    rw [smul_eq_mul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      ←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
    exact le_abs_self _
  refine ⟨hv.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans
      ((le_add_of_nonneg_right ht₀).trans hh₀)),
    (hz.trans (le_abs_self _)).trans ((le_add_of_nonneg_left (norm_nonneg _)).trans
      ((le_add_of_nonneg_right ht₀).trans hh₀)),?_⟩
  intro j hj
  have hm : j ∈ I := Finset.mem_range.mpr ((Finset.mem_Icc.mp hj).2.trans_lt
    (d.restart_level_open hk))
  exact ((hz' _ hm).trans (le_abs_self _)).trans ((Finset.single_le_sum
    (f:=fun i => ‖T i z‖) (fun _ _ => norm_nonneg _) hm).trans
    ((le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans hh₀))
end Clearing

end Board
end Gauge
end Critical.Shield.Method.Vary
