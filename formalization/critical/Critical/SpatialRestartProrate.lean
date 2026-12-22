import Critical.SpatialRestartOffer
import Critical.SpatialRestartShortLoss
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartProrateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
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




local instance spatialRestartProrateSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartProrateBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartProrateVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem restart_floor (hk : k ≤ endIndex) (hN : 100*Real.log 2 ≤ Real.log N) :
    Real.exp (-(2*A)) ≤ (d.site hk).S := by
  have hh : -A + Real.log 2 ≤ Tangent.Radii.phase N A θ k := by
    have hu := d.fit.time_zero
    have hv := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) d.fit.width.le
    simp only [Tangent.Radii.phase,Nat.cast_zero,sub_zero] at hu ⊢
    linarith only [hu,hv,hN]
  have hx : Real.exp (-A) ≤ rad k := by
    have ht := Real.exp_le_exp.mpr hh
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)] at ht
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ht |>.trans (d.fit.brackets hk).1
  rw [d.site_time,show -(2*A) = -A + -A by ring,Real.exp_add,←sq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hx 2

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem restart_cube (hk : k ≤ endIndex) (ha : 7 ≤ A)
    (hM : M+1 ≤ A) (hv : A^2*Real.exp (-A/100) ≤ 1) :
    Alarm.Thermal.Slender (Real.log (rad k)) ∧ A^2*rad k ≤ 1 ∧ M*Real.log N+1 ≤ A^2 := by
  have hp := d.fit.pos hk
  have h₀' := (Real.log_le_iff_le_exp hp).mp (d.radius_upper hk)
  have hc := (mul_le_mul_of_nonneg_left h₀' (sq_nonneg _)).trans hv
  have hr : rad k ≤ 1 := (le_mul_of_one_le_left hp.le (by nlinarith only [ha] : 1 ≤ A^2)).trans hc
  refine ⟨?_,hc,?_⟩
  · unfold Alarm.Thermal.Slender
    rw [Real.exp_log hp]
    exact ⟨hr,(mul_le_mul_of_nonneg_right
      (by nlinarith only [ha,Real.pi_le_four] : 2*Real.pi ≤ A^2) hp.le).trans hc⟩
  have hl := Real.log_pos d.fit.positive
  have hh := (Real.log_le_sub_one_of_pos (zero_lt_one.trans d.fit.positive)).trans
    (by linarith only [d.fit.low] : N-1 ≤ A)
  nlinarith only [ha,mul_le_mul_of_nonneg_right hM hl.le,
    mul_le_mul_of_nonneg_left hh (show 0 ≤ A-1 by linarith)]

variable {d} in
theorem PulseOffer.mono {hk : k ≤ endIndex} {hi : i ≤ k} {x : UnitTorus}
    {a b e a' b' e' : ℝ} (h : d.PulseOffer hk hi X x ρ a b e)
    (ha : a ≤ a') (hb : b ≤ b') (he : e ≤ e') : d.PulseOffer hk hi X x ρ a' b' e' := by
  obtain ⟨Y,hY,hu⟩ := h
  exact ⟨Y,hY.mono ha hb le_rfl he,hu⟩

theorem offer_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M : ℝ) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k i : ℕ} (hk : k ≤ Tangent.Radii.count N A θ)
      (hi : i ≤ k) (X : TangentV) {ρ : ℝ},
      level s N θ i ≤ level s N θ k → d.ThermalReserve 256 →
      4*(d.site (hi.trans hk)).S ≤ (d.site hk).S →
      (d.site hk).S/(d.site (hi.trans hk)).S ≤ A^n →
      d.Proximity (hi.trans hk) X ρ (Real.exp (-40*A)) →
      0 < ρ → ρ/4 ≤ 1 →
      (ν₀).real (d.room.self_of_nhds.safe (level s N θ i))ᶜ ≤
        Real.exp (-256*((historyExponent m+90)*A)) →
      A^2*(A^2*(Tangent.Radii.radius N A θ k)) ≤ A^25*(ρ/4) →
      ∀ x : UnitTorus, d.PulseOffer hk hi X x ρ
        (A^(n*5+123) * (d.physicalReadings.D i X/scaling w A (Tangent.Radii.radius N A θ 0) X))
        (Real.exp ((historyExponent m+42)*A)) (Real.exp (-38*A)) := by
  obtain ⟨g⟩ := leg_rule q
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) (1/100)
    (by norm_num)).eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (((pulse_prices n g.hκ g.hγ g.L (historyExponent m)).and hr).and
      (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (7:ℝ),eventually_ge_atTop (M+1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
    with N hn hn' hM hN A θ s w d k i hk hi X ρ ht hres hb hratio h hρ hρ' hs hv x
  have hA := s.pos
  have ha := hn'.trans d.fit.low
  obtain ⟨⟨hc,he⟩,hf⟩ := hT A (hn.trans d.fit.low)
  rw [Real.rpow_natCast,show -(1/100)*A = -A/100 by ring] at he
  obtain ⟨hl,hu,hm⟩ := d.restart_cube hk ha (hM.trans d.fit.low) he
  have ha' : (d.site hk).S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [hA]))
  have hi' := d.restart_floor (hi.trans hk) hN
  obtain ⟨hp,hu',hv'⟩ := hc (d.site_time hk) ha' hi' hratio
  refine (d.offer g hk hi ht hres (by linarith only [ha]) hf hl hu hb hm h hρ hρ'
    hs (Real.exp_pos _).le x (by positivity) hv).mono ?_ ?_ hv'
  · obtain ⟨hp₀⟩ := d.panel hres (hi.trans hk) X
    simp only [←mul_assoc] at hp ⊢
    exact mul_le_mul_of_nonneg_right hp (hp₀.low (0,0)).pos
  · simp only [←mul_assoc] at hp ⊢
    refine (mul_le_mul_of_nonneg_right (hp.trans hu') (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    ring_nf

end Board
end Gauge
end Critical.Shield.Method.Vary
