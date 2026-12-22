import PaperAlignment.EarlierUniFarSigned
import PaperAlignment.EarlierUniAt

/-! For the complete signed integral, either the old endpoints are separated or the coefficient itself has an exponential gain. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniFarCertificateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local notation "EP" => Op × Input × (ℕ → Op)
local notation "CRow" => C(UnitTorus,ℝ)
local notation "obs" => s.grid.firstFace y
local notation "n₀" => (⌊A⌋₊:ℝ)
variable {v : ℕ → Ω} {X : TangentV} {O : EP}
variable {σ : ℝ} {a : EarlierDrift} {x : UnitTorus} {p : PT}
open SignedKernel

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : BriefRule q hσ} {δ₀ ξ G : ℝ} {M₀ M₁ M₂ : PT → ℂ}

def UniFarCertificate (hi : i ≤ endIndex) (e : s.Shot y) (v : ℕ → Ω)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (f : ℕ) (δ₀ G : ℝ) (p : PT) (K : PT → ℂ) :=
  ∃ (Y : EP → ℝ) (K₀ K₁ : PT → ℂ),
    d.UniProvision hi y a δ₀ (Room.focusedExponent m) v Y ∧
    d.UniOld hi e g (f*2) p v K₀ ∧
    d.UniSignedJump hi e v hσ uσ p a G Y K₁ ∧
    (∀ u, ‖K₁ u‖ ≤ uniFarFactor q hσ uσ y p * (2*(briefGain q hσ uσ*G*d.uniWeight hi p.2 y a u))) ∧
    K = uniCombine A (Real.exp y) p K₀ K₁

/-- All boundary observations at this sample and location use the same coefficient. -/
def uniFarKernel (hi : i ≤ endIndex) (e : s.Shot y) (v : ℕ → Ω)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (f : ℕ) (δ₀ G : ℝ) (p : PT) : PT → ℂ := by
  classical
  exact if h : ∃ K, d.UniFarCertificate hi e v uσ g a f δ₀ G p K then h.choose else 0

def UniRemote (hi : i ≤ endIndex) (y : ℝ) {hσ : 0 < σ} (uσ : σ ≤ 1/100)
    (g : BriefRule q hσ) (a : EarlierDrift) (f : ℕ) (G : ℝ) (p : PT) (K : PT → ℂ) :=
  let η := min (g.κ/6) (lensDecay q hσ uσ/10)
  let r := Real.exp y
  let W := d.uniMajorant hi y uσ g a f G p
  0 < η ∧ ∀ m₀ : ℝ, 1 ≤ m₀ → m₀*r ≤ dist p.1 p.2 → ∀ u : PT,
    m₀*r/2 ≤ dist u.1 u.2 ∨ ‖K u‖ ≤ 3*Real.exp (-(η*m₀))*W u

variable {d} {e}

theorem uni_far_kernel_chosen {hi : i ≤ endIndex} {e : s.Shot y}
    (h : ∃ K, d.UniFarCertificate hi e v uσ g a f δ₀ G p K) :
    d.UniFarCertificate hi e v uσ g a f δ₀ G p (d.uniFarKernel hi e v uσ g a f δ₀ G p) := by
  classical
  rw [uniFarKernel,dif_pos h]
  exact h.choose_spec

theorem UniFarCertificate.plain {hi : i ≤ endIndex} {e : s.Shot y}
    (h : d.UniFarCertificate hi e v uσ g a f δ₀ G p M₂) :
    d.UniCertificate hi e v uσ g a f δ₀ G p M₂ := by
  obtain ⟨Y,K₀,K₁,hY,h₀',h₁,_,he⟩ := h
  exact ⟨Y,K₀,K₁,hY,h₀',h₁,he⟩

theorem UniFarCertificate.remote {hi : i ≤ endIndex} {e : s.Shot y}
    (h : d.UniFarCertificate hi e v uσ g a f δ₀ G p M₂) (hG : 0 ≤ G) :
    d.UniRemote hi y uσ g a f G p M₂ := by
  obtain ⟨Y,K₀,K₁,hY,h₀',h₁,hfar,rfl⟩ := h
  unfold UniRemote
  intro η r W
  have hd : 0 < lensDecay q hσ uσ := (Room.lens_compact_pulse q hσ uσ).choose_spec.choose_spec.2.1
  have hk := g.hκ
  have hη : 0 < η := by unfold η; positivity
  have hr : 0 < r := Real.exp_pos y
  refine ⟨hη,?_⟩
  intro m₀ hm hdist u
  rcases le_or_gt (m₀*r/2) (dist u.1 u.2) with hh|hh
  · exact .inl hh
  right
  have hd' := brief_unit_nn g s.pos.le (f*2)
  have hw : 0 ≤ briefUnit g A (f*2)/r^8 := by positivity
  have ht := dist_triangle p.1 u.1 p.2
  rw [dist_comm p.1 u.1] at ht
  have hx : m₀/2*r ≤ dist u.1 p.1 + dist u.2 p.2 :=
    by linarith only [ht,hdist,hh,dist_triangle u.1 u.2 p.2]
  have hpos : 0 ≤ m₀ := zero_le_one.trans hm
  let E := Real.exp (-(η*m₀))
  have hl : Real.exp (-(g.κ/3*(m₀/2))) ≤ 3*E := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (le_mul_of_one_le_left
      (Real.exp_pos (-(η*m₀))).le (by norm_num : (1:ℝ) ≤ 3))
    exact (mul_le_mul_of_nonneg_right (min_le_left (g.κ/6) (lensDecay q hσ uσ/10)) hpos).trans_eq (by ring)
  have hf : uniFarFactor q hσ uσ y p ≤ 3*E := by
    have hr' : r ≤ dist p.1 p.2 := (le_mul_of_one_le_left hr.le hm).trans hdist
    rw [uniFarFactor,if_pos hr']
    refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg ?_)) (by norm_num))
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hpos).trans ?_
    exact (mul_le_mul_of_nonneg_left ((le_div_iff₀ hr).mpr hdist)
      (by positivity : 0 ≤ lensDecay q hσ uσ/10)).trans_eq (by unfold r;ring)
  have hu : 0 ≤ d.uniWeight hi p.2 y a u := uni_weight_nn _
  have hn : 0 ≤ stripEnvelope p r g.κ (briefUnit g A (f*2)/r^8) u := by unfold stripEnvelope;positivity
  have hc : 0 ≤ briefGain q hσ uσ := by unfold briefGain; positivity
  unfold W uniMajorant
  dsimp only
  rw [uniCombine,Pi.sub_apply,mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_indicator_le_norm_self _ _).trans ((h₀'.1.far hw hr hk u hx).trans
      (mul_le_mul_of_nonneg_right hl hn))
  exact (norm_indicator_le_norm_self _ _).trans ((hfar u).trans
    (mul_le_mul_of_nonneg_right hf (by positivity)))

variable {J₀ C₀ F Z : ℝ}

theorem uni_far_certificate {hi : i ≤ endIndex} {e : s.Shot y}
    (uσ : σ ≤ 1/100) (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A)
    (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(⌊A⌋₊:ℝ)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1)) (ht : Alarm.Thermal.Slender y)
    (hw : (d.site hi).S ≤ (Real.exp y)^2)
    (hδ : 0 < δ₀) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hg : d.RateGates e 0 v v 0 K F G L 1 (Room.focusedExponent m))
    (hb : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (h₁ : d.room.self_of_nhds.Vacant v p.2 (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (h₂ : d.BriefSignedOld hi e g (f*2) p v)
    (h₃ : d.UniTiles i y n p.2 v) :
    let V := focusGrowth q.setup.M G L C₀ n
    d.UniFarCertificate hi e v uσ g a f δ₀ V p (d.uniFarKernel hi e v uσ g a f δ₀ V p) := by
  intro V
  have hP : 0 ≤ V := by
    have := q.setup.nonneg
    unfold V focusGrowth focusMultiplier focusFactor
    positivity
  obtain ⟨Y,hY⟩ := d.uni_provision e hi a δ₀ (Room.focusedExponent m) v
  have hh : d.UniAllPrefixes hi v hσ p.2 y a V Y := by
    intro O ho
    exact (uni_chain hσ (uσ.trans (by norm_num)) hA hn hu hJ hk hw ht.1 hδ.le hG hL
      hg le_rfl (Or.inl rfl) hb h₁ ho h₃ hY).2 _ le_rfl
  obtain ⟨K₀,hK⟩ := h₂
  obtain ⟨K₁,hJ,hfar⟩ := uni_far_jump (e:=e) (p:=p) uσ ht hP hY.1 hh
  exact uni_far_kernel_chosen ⟨_,Y,K₀,K₁,hY,hK,hJ,hfar,rfl⟩

def UniFarAt (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (X : TangentV) {hσ : 0 < σ}
    (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift) (n f : ℕ) (δ₀ G : ℝ)
    (p : PT) (v : ℕ → Ω) (E₀ E₁ E₂ Y₀ Y₁ Y₂ : ℝ) :=
  let c := briefGain q hσ uσ
  let K := d.uniFarKernel hi e v uσ g a f δ₀ G p
  let W := d.uniMajorant hi y uσ g a f G p
  let F (u : PT) := d.briefWarmEntry hσ hi X u v
  let I := ∫ u, K u*F u ∂ν₂
  let Y := Y₂+Y₀+(2*(c*(G*E₁+E₂)) + 2*(c*G)*Y₁)
  d.BriefLocalAt hi e X uσ g a n f G p v E₀ E₁ E₂ Y₀ Y₁ ∧
  d.UniFarCertificate hi e v uσ g a f δ₀ G p K ∧
  d.UniRemote hi y uσ g a f G p K ∧
  Integrable K ν₂ ∧ (∀ u, ‖K u‖ ≤ W u) ∧
  (∀ u, K u ≠ 0 → u ∈ stripBox p (A^3*(A^3*Real.exp y)) ∨
    u ∈ stripBox (p.2,p.2) (A^3*(A^3*Real.exp y))) ∧
  Integrable W ν₂ ∧ (∫ u, W u ∂ν₂) ≤ uniMass g a uσ G A f ∧
  ‖d.shortPointOld e hσ hi X v p - d.shortJumpEdge e hσ hi X v p - I‖ ≤ Y ∧
  ∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
    ‖d.shortRowEntry hσ hl X e.bound e.arc p v -
       (I + d.shortAnnularEntry hσ e i l X p v)‖ ≤ Y

theorem uni_far_at {hi : i ≤ endIndex} {e : s.Shot y} {E₀ E₁ E₂ Y₀ Y₁ Y₂ : ℝ}
    (h : d.UniFarCertificate hi e v uσ g a f δ₀ G p (d.uniFarKernel hi e v uσ g a f δ₀ G p))
    (hA : 10 ≤ A) (hG : 0 ≤ G) (hr : (Real.exp y)^2/(d.site hi).S ≤ A^(f*2))
    (hloc : d.BriefLocalAt hi e X uσ g a n f G p v E₀ E₁ E₂ Y₀ Y₁)
    (h₁ : d.EarlierProbeState (y:=y) i hi X v)
    (h₂ : d.BriefWarmReserve hi X y a δ₀ (Room.focusedExponent m) v E₁)
    (h₃ : d.mildMist hσ uσ y hi X v ≤ E₂)
    (h₄ : Hermitian (Reading.shortReport (d.site hi).positive hσ (d.current hi hi X v)))
    (hy₀ : briefLocalTail g.hκ ((stripPulse g.hκ*g.L)^2) A σ (f*2*7+6) *
      ((d.site hi).S * ‖d.current hi hi X v‖) ≤ Y₀)
    (hy₁ : briefLocalTail a.hκ (stripWarmFactor a.hκ a.L (Real.exp (2*a.κ))) A σ (f*2*9+42) *
      ((d.site hi).S * ‖d.current hi hi X v‖) ≤ Y₁)
    (hy₂ : pulseLoss (d.point e).S (d.site hi).S (g.L*A^2) A g.γ*
      ((d.site hi).S*‖d.current hi hi X v‖) ≤ Y₂) :
    d.UniFarAt hi e X uσ g a n f δ₀ G p v E₀ E₁ E₂ Y₀ Y₁ Y₂ := by
  obtain ⟨hb,hk,hs⟩ := uni_certificate_bounds h.plain
  obtain ⟨hw,hm⟩ := uni_mass_bound (g:=g) (a:=a) (p:=p) (uσ:=uσ) hA hG hr
  have he := uni_signed_earlier h.plain hA hG hr h₁ h₂ h₃ h₄ hy₀ hy₁ hy₂
  refine ⟨hloc,h,h.remote hG,hb,hk,hs,hw,hm,he,?_⟩
  intro l hil hl
  obtain ⟨_,_,_,_,_,_,_,hrow⟩ := hloc.1
  rw [hrow l hil hl,add_sub_add_right_eq_sub]
  exact he


end Board
end Gauge
end Critical.Shield.Method.Vary
end