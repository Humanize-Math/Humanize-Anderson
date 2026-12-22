import Critical.TangentSlotRanged
import Critical.AnnulusFreeRareOutside

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusRareWindowSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareWindowBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareWindowVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

local notation "R₀" => 2*A^11*rad j

def WindowDistant (hj : j < endIndex) (X : TangentV) : Prop :=
  ∀ p : PT, A^2*rad j < dist p.1 p.2 →
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (Real.exp (-40*A)) ∧ ∀ᵐ z ∂ν₀,
      z ∈ ((h₀).safe (level s N θ j)) → ‖Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z) p‖ ≤
        Shot.factor A (r₀) w.2.1.2.1 X * ‖Z z‖

theorem window_idle (hj : j < endIndex) (hx : forward (r₀) w.2.1.2.1 X = 0) :
    d.current hj.le hj.le X =ᵐ[ν₀] 0 := by
  have ht : Capped ν₀ 256 (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) 0 := by
    simpa only [hx,map_zero] using (Bound.zero (μ:=ν₀) (p:=256) (H:=Op)).capped
  have h : Capped ν₀ 256 (d.current hj.le hj.le X) 0 := by
    simpa only [hx,norm_zero,mul_zero,add_zero] using d.current_256 hj.le hj.le X ht
      (d.idle_charge hx hj.le _ (s.scheduled d.fit d.small hj.le).bound)
  obtain ⟨Y,hY,he⟩ := h
  have he₀ := hY.upper
  rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero] at he₀
  have hZ := (eLpNorm_eq_zero_iff hY.measured (by norm_num : (256:ℝ≥0∞) ≠ 0)).mp (by
    simpa only [Nat.cast_ofNat] using he₀)
  filter_upwards [he,hZ] with z h₁ h₂
  exact norm_le_zero_iff.mp (h₁.trans_eq h₂)

private theorem fee_exponent {f : ℝ} (hA : 64 ≤ A) (hh : 0 ≤ H)
    (hf : f ≤ Real.exp (8*A)*H) :
    f*(Real.exp (-40*A)+Real.exp (-40*A)) ≤ Real.exp (-31*A)*H := by
  have h₂ : 2 ≤ Real.exp A := by linarith only [hA,Real.add_one_le_exp A]
  rw [←two_mul]
  calc
    _ ≤ Real.exp (8*A)*H*(Real.exp A*Real.exp (-40*A)) := by gcongr
    _ = _ := by
      rw [mul_right_comm _ H,←Real.exp_add,←Real.exp_add]
      congr 2
      ring

theorem window_touch (hj : j < endIndex) (x : UnitTorus)
    (hA : 64 ≤ A) (hh : 0 ≤ H)
    (hp : d.PulseProximity hj.le X (R₀) (Real.exp (-40*A))) (hd : d.WindowDistant hj X)
    (hc : forward (r₀) w.2.1.2.1 X ≠ 0 → (Shot.factor A (r₀) w.2.1.2.1 X) ≤ Real.exp (8*A)*H)
    (p : PT) (hx : dist p.1 x < rad j/2) :
    let a := (OffBall.rawInfo W (closedBall x (R₀))).le
    Capped ((Twin.law (ν₀) a).restrict (((h₀).safe (level s N θ j)) ×ˢ ((h₀).safe (level s N θ j)))) 2 (fun z =>
      Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.1) p -
      Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.2) p) (Real.exp (-31*A)*H) := by
  intro a
  have hf := Twin.first (ν₀) a
  have hg := Twin.second (ν₀) a
  have hm : MeasurableSet ((h₀).safe (level s N θ j)) := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  have hz := ae_restrict_mem (μ:=Twin.law (ν₀) a) (hm.prod hm)
  by_cases hv : forward (r₀) w.2.1.2.1 X = 0
  · have he := d.window_idle hj hv
    refine ((Bound.zero (p:=2) (H:=ℂ)).capped.mono
      (show 0 ≤ Real.exp (-31*A)*H by positivity)).major ?_
    filter_upwards [ae_restrict_of_ae (hf.quasiMeasurePreserving.ae he),
      ae_restrict_of_ae (hg.quasiMeasurePreserving.ae he)] with z h₁ h₂
    rw [h₁,h₂]
    simp
  have hf₀ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hb := fee_exponent hA hh (hc hv)
  rcases le_or_gt (dist p.2 x) ((R₀)/4) with hn|hn
  · obtain ⟨Z,hZ,hz'⟩ := hp p x hn
    have hu : (Shot.factor A (r₀) w.2.1.2.1 X)*Real.exp (-40*A) ≤ Real.exp (-31*A)*H :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.exp_pos _).le) hf₀.le).trans hb
    have hz₀ : Bound (Twin.law (ν₀) a) 2 Z (Real.exp (-40*A)) :=
      hZ.limit (by decide)
    refine (((hz₀.mono_measure Measure.restrict_le_self).capped.weighted hf₀.le ?_).mono hu)
    filter_upwards [hz,ae_restrict_of_ae (μ:=Twin.law (ν₀) a) hz'] with z h h'
    exact h' h.1 h.2
  have hh' : A^2*rad j < dist p.1 p.2 := by
    have hr := d.fit.pos hj.le
    have h₀' := dist_triangle p.2 p.1 x
    rw [dist_comm p.2 p.1] at h₀'
    have h₁ : 4*A^2 ≤ A^11 := by
      rw [show (11:ℕ) = 9+2 by decide,pow_add]
      gcongr
      exact (by linarith only [hA] : 4 ≤ A).trans (le_self_pow₀ (by linarith) (by decide))
    have h₂ := mul_le_mul_of_nonneg_right h₁ hr.le
    have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith only [hA] : 1 ≤ A) (n:=2)) hr.le
    linarith only [hr,h₀',h₂,h₃,hx,hn]
  obtain ⟨Z,hZ,hz'⟩ := hd p hh'
  have hu := ((((hZ.lift _ hf).norm.add (hZ.lift _ hg).norm (by decide)).limit
    (by decide : 2 ≤ 128)).mono_measure (Measure.restrict_le_self (s:=((h₀).safe (level s N θ j)) ×ˢ ((h₀).safe (level s N θ j)))))
  refine (hu.capped.weighted hf₀.le ?_).mono hb
  filter_upwards [hz,ae_restrict_of_ae (hf.quasiMeasurePreserving.ae hz'),
    ae_restrict_of_ae (hg.quasiMeasurePreserving.ae hz')] with z h h₁ h₂
  refine (norm_sub_le _ _).trans ((add_le_add (h₁ h.1) (h₂ h.2)).trans_eq ?_)
  change (Shot.factor A (r₀) w.2.1.2.1 X)*‖Z z.1‖ + (Shot.factor A (r₀) w.2.1.2.1 X)*‖Z z.2‖ = (Shot.factor A (r₀) w.2.1.2.1 X)*‖‖Z z.1‖ + ‖Z z.2‖‖
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖Z z.1‖ + ‖Z z.2‖),mul_add]

theorem span_far (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (hb : d.RowBudget) (hm : d.Retention)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 16384 ≤ N) (hc : cellPrice N M ≤ N) (hl : M*Real.log N ≤ N)
    (hord : (ord:ℝ) ≤ Real.exp (2*A))
    (hμ : (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hw : d.PulseProximity hj.le X (R₀) (Real.exp (-40*A))) (hd : d.WindowDistant hj X)
    (hσ : forward (r₀) w.2.1.2.1 X ≠ 0 → (Shot.factor A (r₀) w.2.1.2.1 X) ≤ Real.exp (8*A)*H) :
    ∀ (h : ∀ s, (OffBall.regions W).info s ≤ (inferInstance : MeasurableSpace (ℕ → Ω))) (i j' : C₁),
    N^12 < FreeSum.separation t i j' →
    Bound (refreshed (OffBall.regions W) (tile t i) (tile t j') h) 2
      (fun z => d.gapSource hj X (d.exactView hj hp) t i z.1 - d.gapSource hj X (d.exactView hj hp) t i z.2)
      (Real.exp (-14*A)*H) := by
  intro h i j' hj'
  have hr := d.fit.pos hj.le
  have ha := d.fit.low
  have ha' := d.fit.high
  have hn' : 0 < N := by linarith
  have hu : 16*(M*Real.log N)/(ord:ℝ) ≤ R₀ := by
    rw [div_eq_mul_inv,inv_order hj]
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    have hu := mul_le_mul_of_nonneg_right ((by linarith only [hn,ha] : 8 ≤ A).trans (le_self_pow₀ (by linarith only [hn,ha]) (by decide : (10:ℕ) ≠ 0))) s.pos.le
    rw [show (11:ℕ) = 10 + 1 by decide,pow_add,pow_one]
    linarith only [hu,hl,ha]
  have hv : (R₀) < dist (tile t i) (tile t j')/3 := by
    unfold FreeSum.separation at hj'
    rw [one_div, inv_order hj] at hj'
    have h₁ := (lt_div_iff₀ hr).mp hj'
    have h₂ := pow_le_pow_left₀ s.pos.le ha' 11
    rw [mul_pow] at h₂
    have h₃ := mul_le_mul_of_nonneg_right hn (show 0 ≤ N^11 by positivity)
    have h₄ : 6*A^11 ≤ N^12 := by
      rw [show (12:ℕ) = 11 + 1 by decide,pow_add,pow_one]
      linarith only [h₂,h₃,pow_nonneg hn'.le 11]
    linarith only [h₁,mul_le_mul_of_nonneg_right h₄ hr.le]
  have hh' := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hN : 64 ≤ N := by linarith
  exact d.span_window hj hp t i hu hv hb hm hh hf hN hc hord hμ
    (d.window_touch hj (tile t i) (hN.trans ha) hh' hw hd hσ)

end Board
end Gauge
end Critical.Shield.Method.Vary
