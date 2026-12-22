import Critical.TransitArcGreenNear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTrialNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 790000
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

local instance arcTrialNearSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcTrialNearBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => M*Real.log N
local notation "T₀" => (2*(|M*Real.log N|+1))^4



open Shot
local notation "ind" => level s N θ


variable {e r : ℕ}


local notation "ε₀" => Real.exp (-16*A)
local notation "u₀" => (historyExponent m+61)
local notation "hop" => (4*(r+2)+3)



open Clearing

theorem trial_near (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B M θ : ℝ) (f n r : ℕ)
    (hη : historyExponent m+87 ≤ η) (hsep : 2 ≤ θ*r) (hf : 4*pointLag θ n r+3 ≤ f) :
    ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {C C₀ : ℝ} {j k l L a : ℕ} (hj : j < Tangent.Radii.count N A θ)
      (_hl : l ∈ between s N θ j) (_hjk : j ≤ k) (hkj : k ≤ j+1),
      Regime C₀ N θ → pointLag θ n r ≤ j → pointLag θ n r ≤ a →
      pointPower f n (pointLag θ n r) + pointLag θ n r ≤ a →
      d.SensorLine → d.DecisionSignals → ∀ {ε D κ : ℝ}, 0 ≤ ε →
      FrozenWindow s f n 1 K η C ε D κ L →
      ∀ {E : Set (ℕ → Ω)}, (∀ z ∉ E, Cloud.CompactPast s.grid (fun r =>
        d.room.self_of_nhds.frozenMask r z) (level s N θ (j+1)) n f A) →
      ∀ {X : TangentV} {H : ℝ}, 0 ≤ H →
      (∀ i, j-pointLag θ n r ≤ i → i ≤ j →
        d.physicalReadings.D i X ≤ A^(pointLag θ n r)*H) → d.SlotReady X →
        ∀ p : PT, dist p.1 p.2 ≤ A^2*Tangent.Radii.radius N A θ k →
        d.EarlyMajor (hkj.trans hj) (k:=j+1) hj X (j-a) p (sensorRadius s l)
          (A^(a+13)*H/scaling w A (Tangent.Radii.radius N A θ 0) X)
          (Real.exp ((historyExponent m+44)*A)) E := by
  obtain ⟨D,γ,hD,hγ,hw⟩ := Room.warm_half_legs q
  let Q := Multiply q m D
  have hQ : 0 ≤ Q := by
    have h₁ := q.setup.nonneg
    have h₂ := responseGain_nonneg m
    have h₃ := q.setup.loss.pos
    unfold Q Multiply
    positivity
  have hr := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ)) (1/100)
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
  have hc := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(1:ℕ)) (1:ℝ)
    zero_lt_one).const_mul q.setup.loss.K
  rw [mul_zero] at hc
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (((charges (D:=D) f n hQ hγ hη).and hr).and
      ((Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (4/β^2))).and
       (hc.eventually (ge_mem_nhds zero_lt_one))))
  filter_upwards [point_offer_uniform W φ m B M (4*pointLag θ n r),proportional W φ m B (4*pointLag θ n r),
    eventually_ge_atTop (1024:ℝ),eventually_ge_atTop ((pointLag θ n r:ℝ)+1),
    eventually_ge_atTop (M+1),eventually_ge_atTop T,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2))]
      with N hoff hc hN hn hm ht hlog A s w d C C₀ j k l L a hj hl hjk hkj g hlag hlag' hpower
        hd hs ε D' κ he hp E hE X H hH hprior hready p hnear
  let v := pointLag θ n r
  let S := pointChoices θ n r k
  let σ := scaling w A (Tangent.Radii.radius N A θ 0) X
  have ha := s.pos
  have ha' := hN.trans d.fit.low
  have hσ : 0 < σ := Shot.factor_pos A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X
  have hcard : (S.card:ℝ) ≤ A :=
    (Nat.cast_le.mpr (point_card θ n r k)).trans
      (by rw [Nat.cast_add,Nat.cast_one]; exact hn.trans d.fit.low)
  obtain ⟨⟨hfee,hsize⟩,hβ,hg⟩ := hT A (ht.trans d.fit.low)
  rw [Real.rpow_natCast,show -(1/100)*A = -A/100 by ring] at hsize
  change q.setup.loss.K*(A^((1:ℕ):ℝ)*Real.exp (-1*A)) ≤ 1 at hg
  rw [Real.rpow_natCast,pow_one,neg_one_mul,Real.exp_neg,←mul_assoc,←div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul] at hg
  have hk := hkj.trans hj
  have h₄ : 4 ≤ A := by linarith only [ha']
  have h₅ : 4 ≤ N := by linarith only [hN]
  obtain ⟨hsl,_,_⟩ := d.restart_cube hk (by linarith only [ha']) (hm.trans d.fit.low)
    (hsize.trans (by norm_num))
  obtain ⟨h₁,h₂,h₃,h₆⟩ := hfee zero_le_one (by linarith only [ha'] : 1 ≤ A)
  rw [one_mul] at h₂ h₃ h₆
  have hbase₀ : 0 ≤ A^v*H := by positivity
  have ha₀ : pointPower f n v ≤ a-v := by unfold v; omega
  have hbase := point_charges (L:=historyExponent m) h₄ hσ hbase₀ le_rfl h₁ h₂ hcard ha₀
  have hprice : A^(a-v+13)*(A^v*H)/σ = A^(a+13)*H/σ := by
    rw [←mul_assoc,←pow_add,show a-v+13+v=a+13 by unfold v;omega]
  have hchoice := d.point_choices g hk hj hkj hs h₅ hsep (d.expanded_small hk hsize)
    (hlag.trans hjk) (by omega : 4*pointLag θ n r+1 ≤ f) hE p
  have hset (i : ℕ) (hi : i ∈ S) : j-a ≤ i ∧ i ≤ k := by
    obtain ⟨hi₀,hi₁⟩ := Finset.mem_Icc.mp hi
    omega
  refine d.point_select g hk hj hkj p hset hchoice ?_ (hbase.2.2.1.trans_eq hprice) hbase.2.2.2.1 hbase.2.2.2.2
  intro i hi
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hi
  have hstart : pdepth θ 32+2 ≤ j := (Nat.le_add_right _ _).trans hlag
  have hi' : i < k := by omega
  have hi₀ := (hset i hi).2
  have hstep : k ≤ i+v := by unfold v;omega
  obtain ⟨b⟩ := d.clearing g (hk:=hk) (i:=i) hi'
  obtain ⟨hb,hra⟩ := d.slot_compare g hk hi₀ hi' hstep
  obtain ⟨hpos,_⟩ := d.slot_spacing g hj hl le_rfl h₅ (by omega : i+(pdepth θ 32+1) ≤ j)
  obtain ⟨hρ,hρ'⟩ := d.slot_sensor_size hj hl
  obtain ⟨hu,hv⟩ := hready.2 i (hi₀.trans hk)
  have hpr := hv _ hpos
  have hwidth := d.next_width g hj hl hkj
  have hw' : A^2*(A^2*Tangent.Radii.radius N A θ k) ≤ A^25*(sensorRadius s l/4) :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (mul_nonneg (sq_nonneg _) (d.fit.pos hk).le) (by norm_num : (1:ℝ) ≤ 256))
      (sq_nonneg A)).trans hwidth
  have h₀' := point_charges (L:=historyExponent m) h₄ hσ hbase₀
    (hprior i (by omega) (by omega)) h₁ h₂ hcard ha₀
  refine d.point_slice g hnear ((hoff d hk hi₀ X (d.level_le hk hi₀ g) hready.1 hb hra hpr
    hρ hρ' hu hw' p.2).mono h₀'.1 (Real.exp_le_exp.mpr (by linarith only [ha]))
      (Real.exp_le_exp.mpr (by linarith only [ha]))) ?_
  have hratio := (div_le_iff₀ (d.site (hi₀.trans hk)).positive).mp hra
  rw [d.site_time] at hratio
  let site := s.scheduled d.fit d.small hk
  have hc' (z) (hz : z ∉ E) : Cloud.CompactPast s.grid (fun r =>
      d.room.self_of_nhds.frozenMask r z) (level s N θ k) n f A :=
    fun u hu => hE z hz u (hu.trans (d.level_le hj hkj g))
  have hq := b.point_charge hd hs X g (by linarith only [ha'])
    (hratio.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith only [ha'] : 1 ≤ A)
        (by unfold v;omega : 4*v ≤ f)) (d.site _).positive.le))
    he zero_le_one hp hc' hD hγ
    (hw d.room.self_of_nhds site.bound site.arc hsl)
    (hw d.room.self_of_nhds b.open_cut.le (s.grid.arc_right b.cut) (b.slender hsl))
    hready.1 hβ hlog (s.grid.count.trans hg)
    (hc d b X hready.1 hra hpr hρ hρ' hu hwidth p.2)
  exact hq.mono h₀'.2.1 h₃ h₆

end Board
end Gauge
end Critical.Shield.Method.Vary
