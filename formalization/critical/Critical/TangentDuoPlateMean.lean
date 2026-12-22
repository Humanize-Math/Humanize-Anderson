import Critical.TangentDuoPlateSample

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance plateMeanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}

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

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard

variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "last" => s.grid.firstFace (-β*A)

local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance plateMeanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance plateMeanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h
local notation "rad" => b.grid.scale
local notation "front" => (level) (k+1)
local notation "before" => (level) k
local notation "openTime" => s.grid.t ((front)+1)
local notation "span" => 80+2+2*(4*n)


open PlatePulse
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "end₁" => (level) (j+1)
local notation "S₁" => h.safe (end₁)
local notation "k₀" => b.panelIndex j i
local notation "rk" => s.flat_shot b.grid k
local notation "time₁" => b.grid.atTime k
local notation "tube" => A^2*(rad k)


local notation "pay" => Shot.factor A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "vr" => forward (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
local notation "sold" => b.earlierMark k X (vr) (pay) (rk)

/-- Two bounds on the deterministic centering of a report. One uses the
safe earlier measurement, the other only the global operator bound. -/
theorem plate_mean (h₀ : b.PanelWide k X (vr) (pay) (Real.exp A*(pay)) c)
    (hH : (pay) ≤ H) (hD : b.observedDepth k X (rk) ≤ H)
    (hs : (ν₀).real (h.safe (before))ᶜ ≤ Real.exp (-256*((c+64)*A)))
    (hc : 0 ≤ c) (hacc : s.Account (Real.exp (2*A)))
    (hr : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (p : Ends) :
    ‖Reading.report (h.contact (rk).bound (rk).arc).positive (∫ z, (sold) z ∂ν₀) p‖ ≤
      (pay)*min (2*(H/(pay))) (Real.exp ((c+14)*A)) := by
  let T := (sold)
  let a := (h.contact (rk).bound (rk).arc)
  let S := h.safe (before)
  let d := (pay)
  let g (U : Op) := Reading.report a.positive U p
  have ha : 0 < d := Shot.factor_pos _ _ _ _
  have hn := ha.le.trans hH
  have hM := b.earlier_measured k X (vr) d (rk)
  have hc' : Continuous g := by unfold g Reading.report physicalHeatSmoothedKernel; fun_prop
  have he : Bound ((ν₀).restrict S) 128 (fun z => g (T z)) H :=
    (((b.observedDepth_iff k X (rk) rfl hn).mp hD) p).bound (hc'.comp_aestronglyMeasurable hM)
  have hu : Capped ν₀ 256 (fun z => g (T z)) (Real.exp ((c+14)*A)*d) := by
    refine (PanelWide.row b h₀ (rk) p hacc hr (by positivity)).mono ?_
    rw [←mul_assoc,←Real.exp_add]; unfold d; exact le_of_eq (by ring_nf)
  have h₁ := hu.mean (by decide)
  obtain ⟨Y,hY,hy⟩ := hu
  have h₂ := (show Capped ν₀ 128 (fun z => g (T z)) (Real.exp ((c+14)*A)*d)
    from ⟨Y,hY.limit (by decide),hy⟩).safe_mean (h.safe_meas (rk).bound) he
  have hm : Real.sqrt ((ν₀).real Sᶜ)*Real.exp ((c+14)*A) ≤ 1 := by
    have hh : Real.sqrt ((ν₀).real Sᶜ) ≤ Real.exp (-((c+14)*A)) := by
      refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hs.trans ?_⟩
      rw [sq,←Real.exp_add,Real.exp_le_exp]; linarith only [s.pos,mul_nonneg hc s.pos.le]
    refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hh : ‖∫ z, g (T z) ∂ν₀‖ ≤ d*min (2*(H/d)) (Real.exp ((c+14)*A)) := by
    rw [mul_min_of_nonneg _ _ ha.le]
    refine le_min (h₂.trans ?_) (h₁.trans_eq (mul_comm _ _))
    rw [←mul_assoc (Real.sqrt _),mul_left_comm d,mul_div_cancel₀ _ ha.ne',two_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left ha.le hm).trans hH)
  by_cases hi : Integrable T ν₀
  · change ‖(rk).cubeEntry h (∫ z, T z ∂ν₀) p‖ ≤ _
    rw [Shot.cubeEntry_mean _ h _ hi]
    exact hh
  change ‖g (∫ z, T z ∂ν₀)‖ ≤ _
  rw [integral_undef hi]
  simp only [g,Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.zero_apply,
    inner_zero_right,mul_zero,norm_zero]
  exact (norm_nonneg _).trans hh

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem plate_volume_cost (hA : 16 ≤ A) (hD : |D₀| ≤ A) :
    |D₀*Real.log A|+1 ≤ A^2 ∧ (2*(|D₀*Real.log A|+1))^4 ≤ A^12 := by
  have ha : 0 < A := by linarith
  have h₁ : 1 ≤ A := by linarith
  have h₂ : |D₀*Real.log A|+1 ≤ A^2 := by
    rw [abs_mul,abs_of_nonneg (Real.log_nonneg h₁)]
    linarith only [mul_le_mul hD (Real.log_le_sub_one_of_pos ha)
      (Real.log_nonneg h₁) ha.le,h₁]
  exact ⟨h₂, (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(|D₀*Real.log A|+1))
    (mul_le_mul (by linarith only [hA] : (2:ℝ) ≤ A) h₂ (by positivity) ha.le) 4).trans_eq
      (by ring)⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem cube_tube (hA : 16 ≤ A) (hD : |D₀| ≤ A)
    (x : UnitTorus) {p : Ends} (hp : p ∈ Shot.cube (rad k) (D₀*Real.log A) x) :
    dist p.1 x ≤ tube ∧ dist p.2 x ≤ tube := by
  have hs : 0 < rad k := Real.exp_pos _
  have hm : D₀*Real.log A+1 ≤ A^2 :=
    (add_le_add (le_abs_self _) le_rfl).trans (plate_volume_cost hA hD).1
  constructor
  · exact hp.1.le.trans ((half_le_self hs.le).trans (le_mul_of_one_le_left hs.le
      (one_le_pow₀ (show 1 ≤ A by linarith))))
  rw [dist_comm]
  exact (dist_triangle x p.1 p.2).trans (by
    rw [dist_comm x]; linarith only [hp.1,hp.2,mul_le_mul_of_nonneg_right hm hs.le,hs])

theorem plate_cost (hA : 16 ≤ A) (hD : |D₀| ≤ A)
    (z : ℕ → Ω) (x : UnitTorus) {Q : ℝ} (hQ : 0 ≤ Q)
    (hp : ∀ p : Ends, dist p.1 x ≤ tube → dist p.2 x ≤ tube →
      ‖Reading.report (h.contact (rk).bound (rk).arc).positive ((sold) z - ∫ b, (sold) b ∂ν₀) p‖ ≤ (pay)*Q) :
    ‖b.panelSlot X k x z‖ ≤ A^12*Q := by
  let T := (sold)
  have he : (rk).blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) (before)) = T :=
    funext (b.full_row k X (rk))
  have hr : 0 < rad k := Real.exp_pos _
  have hpay := Shot.factor_pos A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
  have h₀ : ‖b.terminalReading k X x z‖ ≤ (2*(|D₀*Real.log A|+1))^4*((pay)*Q) := by
    unfold terminalReading Shot.cellReading
    rw [he]
    unfold cubeIntegral
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ((rad k)^8)⁻¹)]
    refine (mul_le_mul_of_nonneg_left ((norm_setIntegral_le_of_norm_le_const
      (C:=(pay)*Q) (measure_lt_top _ _) ?_).trans
      (mul_le_mul_of_nonneg_left (cube_volume hr _ _) (by positivity))) (by positivity)).trans_eq ?_
    · intro p h₁
      obtain ⟨h₂,h₃⟩ := b.cube_tube hA hD x h₁
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hp p h₂ h₃)
    field_simp
    ring
  rw [panelSlot,norm_div,Real.norm_of_nonneg hpay.le,div_le_iff₀ hpay]
  exact h₀.trans ((mul_le_mul_of_nonneg_right (plate_volume_cost hA hD).2
    (mul_nonneg hpay.le hQ)).trans_eq (by ring))

theorem plate_caps (h₀ : b.PanelWide k X (vr) (pay) (Real.exp A*(pay)) c)
    (hc : 20 ≤ c) (hD : |D₀| ≤ A) (hv : ‖(vr)‖ ≤ Real.exp (8*A)*(pay))
    (hA : 16 ≤ A) (hβ : 4/β^2 ≤ Real.exp A)
    (hk : (s.grid.k:ℝ)+1 ≤ Real.exp (2*A)) (hacc : s.Account (Real.exp (2*A)))
    (ht : 1/(h.contact (rk).bound (rk).arc).S ≤ Real.exp (3*A))
    (hp : A^12 ≤ Real.exp A)
    (hR : Reading.report_bound.choose ≤ Real.exp A)
    (x : UnitTorus) :
    Capped ν₀ 256 (b.panelSlot X k x) (Real.exp ((c+25)*A)) := by
  have ha := Shot.factor_pos A (r₀) (Prod.fst (Prod.snd (Prod.fst (Prod.snd w)))) X
  obtain ⟨Z,hZ,hz⟩ := PanelWide.all_costs b h₀ hc ha hv hA hβ hk hacc (rk) ht
  have hcap : Capped ν₀ 256 (sold) ((pay)*Real.exp ((c+6)*A)) :=
    hZ.capped.weighted ha.le (hz.mono fun _ h => h.1.trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le))
  have hread : Shot.readingCost (D₀*Real.log A)*(h.contact (rk).bound (rk).arc).S ≤ Real.exp A*Real.exp A := by
    refine (mul_le_of_le_one_right (readingCost_pos _) (h.observation_time (rk).bound (rk).arc)).trans ?_
    exact mul_le_mul hR ((plate_volume_cost hA hD).2.trans hp) (by positivity) (Real.exp_pos _).le
  have hrad : 0 < rad k := Real.exp_pos _
  have he : (rk).blockRow h (r₀) X (b.terminalValue k X (b.terminalWalk X k) (before)) = (sold) :=
    funext (b.full_row k X (rk))
  have hmain := (hcap.center (by decide)).weighted (g:=b.panelSlot X k x)
    (show 0 ≤ (Real.exp A*Real.exp A)/(pay) by positivity)
  refine (hmain (.of_forall fun z => ?_)).mono ?_
  · unfold panelSlot terminalReading Shot.cellReading
    rw [he,norm_div,Real.norm_of_nonneg ha.le,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (((rk).cube_cost h (h.observation_time (rk).bound (rk).arc)
      hrad _ _ x).trans (mul_le_mul_of_nonneg_right hread (norm_nonneg _))) ha.le
  have hh : (Real.exp A*Real.exp A)/(pay) *
      ((pay)*Real.exp ((c+6)*A)+(pay)*Real.exp ((c+6)*A)) =
      (Real.exp A*Real.exp A)*(2*Real.exp ((c+6)*A)) := by field_simp;ring
  rw [hh]
  have hu : 2 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,hA]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
    (by positivity)).trans ?_
  simp only [←Real.exp_add,Real.exp_le_exp]
  linarith only [hA]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

