import PaperAlignment.EarlierUniRectangles
import PaperAlignment.EarlierUniPinnedBare
import PaperAlignment.EarlierUniBarePhysical

/-! An input-independent price under every coupling with the correct marginals. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectFirstUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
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


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)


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


variable {r U t : ℝ}

local notation "pairs" => ((ℕ → Ω) × (ℕ → Ω))

def RectCost (P : ProbabilityMeasure Ω) (ρ : ℕ) (Y : pairs → ℝ) (S : ℝ) :=
  ∀ (μ : Measure pairs) [IsProbabilityMeasure μ],
    MeasurePreserving Prod.fst μ (Seed.product P : Measure (ℕ → Ω)) →
    MeasurePreserving Prod.snd μ (Seed.product P : Measure (ℕ → Ω)) → Bound μ ρ Y S

theorem RectCost.law {ρ : ℕ} {Y : pairs → ℝ} {S : ℝ}
    (h : RectCost P ρ Y S) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (x : UnitTorus) (U : ℝ) : Bound (twins W (testing U x)) ρ Y S :=
  h _ (Twin.first ν₀ (rawInfo W (testing U x)).le) (Twin.second ν₀ (rawInfo W (testing U x)).le)

variable (d) in
def RectFirstWith {σ : ℝ} (hσ : 0 < σ) (e : s.Shot y) (D E : Set (ℕ → Ω)) (x : UnitTorus)
    (U R δ : ℝ) (Y : pairs → ℝ) :=
  ∀ V : Input, ∀ᶠ b in Room.pinned W (testing U x), b.1 ∉ D → b.2 ∉ D → b.1 ∉ E → b.2 ∉ E →
    b.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    b.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ a : PT, dist x a.1 ≤ R/240 → dist x a.2 ≤ R/240 →
      ‖d.lensFirstEntry e hσ V a b.2-d.lensFirstEntry e hσ V a b.1‖ ≤
        Y b * shortSize s V * earlierDecayFloor δ ((Room.focusedExponent m-21)*A) (R/Real.exp y)

variable (d) in
def rectBase {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (J F : ℝ) (i l : ℕ) (v : pairs) :=
  initialCost β (lensCost q hσ uσ) (q.setup.potential*A^i) J
    (((1+2*F)*A^(i+l)*s.startTime)*((h₀).width v.1 + (h₀).width v.2))

theorem rect_base_cost {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (hn : 0 < n)
    (ht : Bound ν₀ n (h₀).width (A^5/s.startTime))
    (hJ : 0 ≤ J) (hD : 0 ≤ F) :
    RectCost P n (d.rectBase hσ uσ J F i l) (uniFirstTariff q hσ uσ A J F i l) := by
  intro μ _ hp hq
  have ha := s.pos
  have hb := q.setup.bound
  have hc := lensCost_pos hσ uσ q
  have hT := s.startTime_pos
  have hh := initialCost_pair (ν:=μ) q.beta hc.le
    (by positivity : 0 ≤ q.setup.potential*A^i) hJ hn ht hp hq
    (by positivity : 0 ≤ (1+2*F)*A^(i+l)*s.startTime)
  rw [show (1+2*F)*A^(i+l)*s.startTime*(A^5/s.startTime+A^5/s.startTime) =
    (1+2*F)*(2*A^(i+l+5)) by rw [pow_add _ (i+l)];field_simp;ring] at hh
  exact hh

variable {D' E' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}

theorem rect_first_with {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
    (hw : ‖w.2.1.2.1‖ ≤ 1) (hS : (obsA).S ≤ A^i*s.startTime) (hJ : 0 ≤ J)
    (hδ : 0 < δ) (hδ' : δ ≤ lensDecay q hσ uσ/10) (hγ : δ ≤ γ)
    (hp : RateProbes s K₁) (hj : (1+allGain m K₁)^(s.grid.firstFace y) ≤ A^l)
    (hK : 0 ≤ K') (hC : 0 ≤ C) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hR : Real.exp y ≤ R) (hU : 1200^(2*n)*R ≤ U₀) (hA : 1200^(2*n)*R ≤ A^3*Real.exp y)
    (hη : δ ≤ η) (hα : δ ≤ α/4) (hζ : δ ≤ ζ₁) (hT : 0 ≤ T)
    (h₁ : Real.exp (-(6*A)) ≤ s.startTime)
    (h₂ : s.grid.firstFace y < s.grid.k)
    (h₃ : U₀/5+2*m.padding φ (h₀).data.i s.grid (s.grid.firstFace y) ≤ U₀)
    (h : d.BareObservation e D' n Y₀)
    (g : d.PinnedWindow e E' D G L α K F) (hD : D*Real.exp y ≤ U₀)
    (hp' : ∀ᶠ b in Room.pinned W (testing U₀ x),
      (h₀).ProbeWindow (obs) x b.1 b.2 U₀ K' C η (T*Real.exp (-(ζ₁*(U₀/obsR)))))
    (hr : ∀ V : Input, ∀ᶠ b in Room.pinned W (testing U₀ x),
      b.1 ∈ (h₀).safe (obs) → b.2 ∈ (h₀).safe (obs) →
      d.NearInputs e V x R (J*Real.exp (-(γ*(R/obsR)))) b.1 b.2) :
    d.RectFirstWith hσ e D' E' x U₀ R δ
      (d.rectBase hσ uσ J (earlierJetPrice q (2*n) K' C G L*(T+1)) i l) := by
  let ξ₀ := Room.focusedExponent m
  have hξ : 22 ≤ ξ₀ := by unfold ξ₀ Room.focusedExponent;linarith only [historyExponent_nonneg m]
  have hR' := (Real.exp_pos _).trans_le hR
  have hu : R ≤ U₀ := (le_mul_of_one_le_left hR'.le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1200))).trans hU
  have hm := q.setup.nonneg
  have h₄ := earlier_jet_coeff_nn q hK hC
  have h₅ : 0 ≤ earlierJetPrice q (2*n) K' C G L*(T+1) := by
    unfold earlierJetPrice earlierMultiplier; positivity
  intro V
  obtain ⟨h₆,h₇,h₈,h₉⟩ := uni_decay_floor (Real.exp_pos y) hR'.le hu hT hη hζ hα hδ hξ s.pos.le h₁
  filter_upwards [g x hD, hp', hr V, (h₀).pinned_jet d.room V h₂ x h₃]
    with b hb hp₁ hr₁ ht₁ h₁' h₂' h₃' h₄' hz hz' a ha hb'
  have hg : d.RateGates e x b.1 b.2 U₀ K F G L (earlierRateScale α ξ₀ A (U₀/4/obsR)) ξ₀ :=
    hb h₃' h₄' hz hz'
  refine d.uni_first_delta e hσ uσ (hr₁ hz hz') ha hb' hw hS hJ hδ' hγ hp hj h₅ ?_
  exact (earlier_initial_finite hp₁ hg (hδ.le.trans hη) hK hC hG hL hR hU hA
    h₆ h₇ h₈ h₉ (ht₁ hz hz') h h₁' h₂' hw hp hj).trans_eq (by ring)
theorem rect_first_prepared {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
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
        d.BareObservation e D' n Y → d.PinnedWindow e E' D G L α K F →
        ∃ Y : pairs → ℝ, RectCost P p Y
          (uniFirstTariff q hσ uσ A J₀ F₀ (f*2+4) ((f*2+4)*l)) ∧
        ∀ (x : UnitTorus) {U : ℝ}, D₀*Real.exp y ≤ U →
        d.RectFirstWith hσ e D' E' x U (uniFirstRadius A y U n) δ Y := by
  obtain ⟨D₁,J₀,γ,hD₁,hJ₀,hγ,hr⟩ := pinned_near_warm W φ m B family.profiles
  obtain ⟨D₂,K',C',η,T,ζ₁,hD₂,hK',hC',hη,hT,hζ,hg⟩ := pinned_columns W φ m B family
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
  intro f k hk y e h₁ h₂ hs D' E' Y K F hd' he'
  refine ⟨_,rect_base_cost (d:=d) hσ uσ hpp hy hJ₀.le hF₀,?_⟩
  intro x U h₃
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
  refine rect_first_with (x:=x) (R:=R) hσ uσ hw' hS hJ₀.le hδ
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    hp₁ (hl hj ht') hK'.le hC'.le hG' hL'
    ((le_mul_of_one_le_left (Real.exp_pos _).le hD₁).trans hR) (hR₁.trans (min_le_left _ _)) (hR₁.trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hT.le hf hj
    (by linarith only [hp₂,hU]) hd' he' hU₀ ?_ ?_
  · filter_upwards [hg d.room.self_of_nhds hj (x:=x) (Real.exp_pos y)
      ((Real.sqrt_le_sqrt ht₀).trans_eq heq) hU₂ (by linarith only [hp₂])] with z hh j h₁ h₂ v hv t r l f
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hh j h₁ h₂ v hv l
    exact ⟨h₁,h₂,h₃.1,h₄⟩
  intro V
  exact hr d e hj hsmall V x hR (by linarith only [hR₂,hp₂,hU])



end Board
end Gauge
end Critical.Shield.Method.Vary
end