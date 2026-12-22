import PaperAlignment.EarlierUniProbes

/-! Initial expansion with every gate, for the same resampling ball and a common event. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierUniStartUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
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



variable {V : Input} {γ η T δ α ζ₁ K' K₁ : ℝ} {e}

def uniFirstRadius (A y U : ℝ) (n : ℕ) := min U (A^3*Real.exp y) / earlierDilation n

theorem uni_first_prepared {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    (n : ℕ) {D G L α : ℝ} (hD : 1 ≤ D) (hG : 1 ≤ G) (hL : 1 ≤ L) (hα : 0 < α) :
    ∃ D₀ J₀ F₀ δ : ℝ, ∃ l : ℕ, D ≤ D₀ ∧ 0 < J₀ ∧ 0 ≤ F₀ ∧ 0 < δ ∧
    ∀ p : ℕ, 0 < p → ∀ᶠ N in atTop, ∀ {A θ M J C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
      ∀ f : ℕ, ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ) (e : s.Shot y),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        Real.exp y ≤ (⌊A⌋₊:ℝ)^f * Tangent.Radii.radius N A θ 0 →
        ∀ {D' E' : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ} {K F : ℝ},
        d.BareObservation e D' n Y → d.UniWindow e E' D G L α K F →
        ∀ (x : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U →
        d.UniFirstTwins hσ e D' E' x p U (uniFirstRadius A y U n) δ
          (uniFirstTariff q hσ uσ A J₀ F₀ (f*2+4) ((f*2+4)*l)) := by
  obtain ⟨D₁,J₀,γ,hD₁,hJ₀,hγ,hr⟩ := near_inputs W φ m B family.profiles
  obtain ⟨D₂,K',C',η,T,ζ₁,hD₂,hK',hC',hη,hT,hζ,hg⟩ := earlier_probe_physical W φ m B family
  obtain ⟨b,K₁,hb,hp⟩ := family.profiles
  obtain ⟨l,hl⟩ := grow_plate (W:=W) (φ:=φ) q m K₁
  have hd : 0 < lensDecay q hσ uσ := (Room.lens_compact_pulse q hσ uσ).choose_spec.choose_spec.2.1
  let δ := min (min (lensDecay q hσ uσ/10) γ) (min η (min (α/4) ζ₁))
  have hδ : 0 < δ := by unfold δ; positivity
  let D₀ := max D (max (D₁*earlierDilation n) (max D₂ (8*(φ.radius+m.d.φ.radius))))
  have hG' := zero_le_one.trans hG
  have hL' := zero_le_one.trans hL
  have hm := q.setup.nonneg
  have hc := earlier_jet_coeff_nn q hK'.le hC'.le
  let F₀ := earlierJetPrice q (2*n) K' C' G L*(T+1)
  have hF₀ : 0 ≤ F₀ := by unfold F₀ earlierJetPrice earlierMultiplier; positivity
  refine ⟨D₀,J₀,F₀,δ,l,le_max_left _ _,hJ₀,hF₀,hδ,?_⟩
  intro p hpp
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (hr.and (hg.and ((Method.meshes hp q.setup).and
    ((Room.width_moment hpp W φ m hB).and (plane_universal (W:=W) (B:=B) φ m)))))
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (200*Real.pi),
    eventually_ge_atTop D₀, eventually_ge_atTop (8*(2+1+B+1)*Real.exp 2)] with N hN hπ hlarge hA A θ M J C x₀ s d hfit hx
  obtain ⟨hr,hg,hm,hw,hplane⟩ := hN₀ A (hN.trans d.fit.low)
  have hw' : ‖x₀.2.1‖ ≤ 1 := by
    have hg' := nonneg_of_mul_nonneg_left (Real.pi_pos.le.trans hx.strength.1)
      (Real.sqrt_pos.mpr s.pos)
    have hsqrt : 8 ≤ Real.sqrt A := (Real.le_sqrt (by norm_num) s.pos.le).mpr
      (by norm_num; linarith only [s.large])
    rw [Real.norm_of_nonneg hg']
    have hh : x₀.2.1 * Real.sqrt A ≤ 8 :=
      hx.strength.2.trans (by linarith only [Real.pi_le_four])
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact hh.trans hsqrt) (Real.sqrt_pos.mpr s.pos)
  have hp₁ : RateProbes s K₁ := by
    intro i hi y k
    refine le_trans (Method.weight_lower (Real.sqrt_pos.mpr (s.grid.pos _)) ?_ hb y _) (hm s.grid i hi y k)
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,(s.grid.unit _ hi).trans_eq (one_pow _).symm⟩
  have hy := hw d.room.self_of_nhds d.room ((half_le_self s.pos.le).trans_eq (neg_neg A).symm)
  have ha := hplane d.room.self_of_nhds (neg_neg A).ge (coord 1) (coord_le _) K₁ hp₁
  have hf : Real.exp (-(6*A)) ≤ s.startTime := by
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
    exact (div_le_iff₀ s.startTime_pos).mp ha.delay
  intro f k hk y e h₁ h₂ hs D' E' Y K F hd' he' x U h₃
  obtain ⟨hj,hS,ht'⟩ := d.short_window hk (hA.trans d.fit.low) h₁ h₂ hs
  rw [←d.point_time e] at hS
  have hh := ((Real.le_log_iff_exp_le (d.fit.pos hk)).mpr h₂).trans (d.radius_upper hk)
  have hsmall : Alarm.Thermal.Slender y := by
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [hh,s.pos]),?_⟩
    rw [←le_div_iff₀ (Real.exp_pos y),one_div,←Real.exp_neg]
    linarith only [hπ.trans d.fit.low,hh,Real.add_one_le_exp (-y)]
  have ht₀ := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht₀
  have heq : Real.sqrt ((Real.exp y)^2) = Real.exp y := Real.sqrt_sq (Real.exp_pos _).le
  have h₀₁ := ((d.fit.site_le hfit (Nat.zero_le k) hk.le).trans h₁).trans_eq heq.symm
  have hpad := d.tiny_padding (d.earlier_board_strength hx).1 hj le_rfl h₀₁ ht₀
  rw [heq] at hpad
  have hp₂ : m.padding φ d.room.self_of_nhds.data.i s.grid (s.grid.firstFace y) ≤ U/4 := by
    have h := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (le_refl D₀)).2).2).2
    linarith only [hpad,mul_le_mul_of_nonneg_right h (Real.exp_pos y).le,h₃]
  have hD' := max_le_iff.mp (le_refl D₀)
  have hU₀ := (mul_le_mul_of_nonneg_right hD'.1 (Real.exp_pos y).le).trans h₃
  have hU : 0 < U := (mul_pos (by linarith only [hD] : 0 < D) (Real.exp_pos _)).trans_le hU₀
  have h₄ : D₀*Real.exp y ≤ A^3*Real.exp y := by
    refine mul_le_mul_of_nonneg_right ((hlarge.trans d.fit.low).trans ?_) (Real.exp_pos _).le
    exact le_self_pow₀ (by linarith only [s.large]) (by decide)
  have hU₁ := (mul_le_mul_of_nonneg_right (max_le_iff.mp hD'.2).1 (Real.exp_pos y).le).trans (le_min h₃ h₄)
  have hU₂ := (mul_le_mul_of_nonneg_right (max_le_iff.mp (max_le_iff.mp hD'.2).2).1
    (Real.exp_pos y).le).trans h₃
  let U' := min U (A^3*Real.exp y)
  have hU' : 0 < U' := lt_min hU (by have := s.pos; positivity)
  let R := U'/earlierDilation n
  have hd₁ : 0 < earlierDilation n := by unfold earlierDilation; positivity
  have hR : D₁*Real.exp y ≤ R := (le_div_iff₀ hd₁).mpr ((mul_right_comm _ _ _).trans_le hU₁)
  have hR₁ : 1200^(2*n)*R ≤ U' := by
    unfold R earlierDilation
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [show 0 ≤ (1200:ℝ)^(2*n)*U' by positivity]
  have hR₂ : R ≤ U/4 := by
    refine le_trans (div_le_div_of_nonneg_left hU'.le (by norm_num : (0:ℝ) < 4) ?_)
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  refine uni_first_twins (x:=x) (R:=R) hσ uσ hpp hy hw' hS hJ₀.le hδ
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    hp₁ (hl hj ht') hK'.le hC'.le hG' hL'
    ((le_mul_of_one_le_left (Real.exp_pos _).le hD₁).trans hR) (hR₁.trans (min_le_left _ _)) (hR₁.trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hT.le hf hj
    (by linarith only [hp₂,hU]) hd' he' hU₀ ?_ ?_
  · exact hg d.room.self_of_nhds hj (Real.exp_pos y)
      ((Real.sqrt_le_sqrt ht₀).trans_eq heq) hU₂ (by linarith only [hp₂])
  intro V
  exact hr d e hj hsmall V x hR (by linarith only [hR₂,hp₂,hU])


end Board
end Gauge
end Critical.Shield.Method.Vary
end