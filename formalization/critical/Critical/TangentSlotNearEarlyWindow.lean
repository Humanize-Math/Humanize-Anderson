import Critical.TangentSlotNearEarlyApply
import Critical.TangentSlotNearEarlyProfile
import Critical.TangentSlotNearEarlySpend
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearEarlyWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearEarlyWindowSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearEarlyWindowBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



/-- No earlier marked moment is required on the initial logarithmic window. -/
theorem early_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (b : InitialLenses q) (hθ : 0 < θ) (M D : ℝ) :
    ∀ᶠ N in atTop, ∀ {A J F C ρ : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M),
      DecisionJets W φ m B → d.DecisionSignals → w ∈ Plate β J A →
      1 ≤ w.2.1.2.1*A → 1 ≤ F → nearThreshold m φ M ≤ F → ρ ≤ b.γ/4 →
      ∀ {j : ℕ}, ∀ hj : j < Tangent.Radii.count N A θ,
      j ≤ pdepth θ 32 →
      d.SafeCost → (∀ i < j+1, ∀ hi : i ≤ Tangent.Radii.count N A θ, d.Calibrated hi) →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64) {u v : ℝ}, |u| ≤ N →
        |v| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      ∀ x : TangentV,
        let z := h.geometry d.fit hg hq
        let p := z.budget h.ready
        let X := Tangent.Match.trial u v p.g x
        let H := d.request p z.size x X j
        0 < H → d.SilentTests X hj w.2.1.2.1 H ρ F D := by
  obtain ⟨o,ho,hprofile⟩ := early_profile W φ m hB hp θ M
  have he := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) (1/100) (by norm_num)
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    (he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1)))
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop b.C,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (half_pos hθ)).eventually (eventually_ge_atTop (max 20000000 b.C)),
    eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius,
    eventually_ge_atTop m.dependency,eventually_ge_atTop (Real.exp 2 * (8*(2+1+B+1))),
    eventually_ge_atTop (2*D),eventually_ge_atTop (200*Real.pi),
    early_spend hθ b.pos o,hprofile]
    with N hn₀ hn₁ hn hN hφ hm ha hB' hD hπ hc ha₀ A J F C ρ w s d hd hs hw
      hg' hF hF' hρ j hj hj' hs₀ hc₀ h hg hq u v h₁ h₂ x z p₀ X H hH
  intro l hl t hx hu hl₁ p _
  have hn' := d.fit.low
  have hl' := hl.2.trans_lt (d.level_open hj)
  obtain ⟨hb,hV,hv,hT⟩ := ha₀ d hw hj hj' hl hx hu.2 hs₀ hc₀ h hg hq h₁ h₂ x
  have hA := hn.trans hn'
  have ha' := s.pos
  have hd' : D*A*Real.exp t ≤ A^3*Real.exp t/2 := by
    have hh := mul_le_mul_of_nonneg_right (hD.trans hn') ha'.le
    have hh' : 2*(D*A) ≤ A^3 := by
      linarith only [hh,pow_le_pow_right₀ hA (by decide : 2 ≤ 3)]
    linarith only [mul_le_mul_of_nonneg_right hh' (Real.exp_pos t).le]
  have hsmall : Alarm.Thermal.Slender t := by
    have hs' := hu.2.trans (d.radius_upper hj)
    have hπ' := hπ.trans hn'
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [hs',ha']),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [hπ',hs',Real.add_one_le_exp (-t)]
  have hAt : A^3*Real.exp t ≤ 1 := by
    have hh := h₀' A (hn₀.trans hn')
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      show -(1/100)*A = -A/100 by ring] at hh
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu.2.trans (d.radius_upper hj)))
      (pow_nonneg ha'.le _)).trans hh
  let V := d.testedMark X (lagged hj) hl₁ hx p
  let Q := d.calm (nearFace s N θ j) l p.1 t
  let pay := insertionRate N*w.2.1.2.1^2*H/(radiusTime t)^3/8
  have prove (R : ℝ) (hz : Cubic.Warm.zone N F θ (radiusTime t) ≤ R)
      (hr' : R < D*A*Real.exp t) :
      (2*R ≤ dist p.1 p.2 → Capped ((Seed.product P : Measure (ℕ → Ω)).restrict Q) 4 V
        (pay*Cubic.Warm.loss N ρ F (radiusTime t) R)) ∧
      Capped ((twins W (testing R p.1)).restrict (Q ×ˢ Q)) 4 (fun z => V z.1 - V z.2)
        (pay*Cubic.Warm.loss N ρ F (radiusTime t) R/4) := by
    have hR := narrow_zone hθ (Real.exp_pos t) hn hF hz
    have hR' : R ≤ A^3*Real.exp t := by linarith only [hR,Real.exp_pos t,hr',hd']
    have hv₀ : max 20000000 b.C ≤ R/Real.exp t := by
      rw [Cubic.Warm.zone,radiusTime,Real.sqrt_sq (Real.exp_pos t).le] at hz
      have hn₀' := zero_lt_one.trans_le hn
      refine hN.trans ((le_add_of_nonneg_right (Real.log_nonneg hn)).trans ?_)
      exact (le_mul_of_one_le_left
        (add_nonneg (Real.rpow_nonneg hn₀'.le _) (Real.log_nonneg hn)) hF).trans
        ((le_div_iff₀ (Real.exp_pos t)).mpr hz)
    have hR₀ := (le_div_iff₀ (Real.exp_pos t)).mp (max_le_iff.mp hv₀).1
    have he' := d.near_clear hd hs h hθ (Nat.sub_le j 1) X hw hj hl.1 hl' hu.1 hx hF'
      hz hR' ((hB'.trans hn').trans (le_self_pow₀ hA (by decide : (2:ℕ) ≠ 0)))
      (hφ.trans hn') (hm.trans hn') (ha.trans hn') p.1
    have hL : b.C ≤ A^o := (hn₁.trans hn').trans (le_self_pow₀ hA (Nat.ne_of_gt ho))
    obtain ⟨hz₁,hz₂⟩ := d.early_apply b hs (lagged hj) X hl' hx hsmall p Q
      (d.calm_measured _ hl₁ _ _) (fun _ hz => hz.1) hR₀ (hR'.trans hAt)
      (max_le_iff.mp hv₀).2 hb (one_le_pow₀ hA) hL hH hV hv hT
      (he'.mono fun _ hz h₁' h₂' => hz h₁'.1 h₂'.1 h₁'.2 h₂'.2)
    have hcost := hc hn hn' d.fit.high hg' hH.le (Real.exp_pos t) hF hρ hz
    refine ⟨fun hxy => (hz₁ hxy).mono ?_,hz₂.mono ?_⟩
    · have hpos := (hz₁ hxy).pos
      unfold initialError at hpos ⊢
      unfold pay radiusTime
      linarith only [hpos,hcost]
    change _ ≤ insertionRate N*w.2.1.2.1^2*H/(Real.exp t^2)^3/8*
      Cubic.Warm.loss N ρ F (Real.exp t^2) R/4
    unfold initialError
    linarith only [hcost]
  exact ⟨fun R hz hr' => (prove R hz hr').1,fun R hz hr' => (prove R hz hr').2⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
