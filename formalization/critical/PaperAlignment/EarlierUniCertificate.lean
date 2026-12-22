import PaperAlignment.EarlierUniSigned
import PaperAlignment.EarlierUniTrim
import PaperAlignment.EarlierBriefSignedOld

/-! Construction of one signed transport kernel independent of the tested velocity. The certificate records the two true transfer functionals before truncation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniCertificateUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def UniOld (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y)
    (g : BriefRule q hσ) (n : ℕ) (p : PT) (v : ℕ → Ω) (K : PT → ℂ) :=
  let b := d.site hi
  let a := d.point e
  let r := Real.exp y
  let V := fun x => Shot.returned a b v (Shot.shortNormal a hσ x)
  let D := briefUnit g A n
  let E := pulseLoss a.S b.S (g.L*A^2) A g.γ
  StripKernel p r g.κ (D/r^8) K ∧
    ∀ T : Op,
    ‖((a.S^3*b.base^2:ℝ):ℂ)*⟪V p.1,T (V p.2)⟫_ℂ -
      ∫ u, K u * Reading.shortReport b.positive hσ T u ∂ν₂‖ ≤ E*(b.S*‖T‖)


def UniCertificate (hi : i ≤ endIndex) (e : s.Shot y) (v : ℕ → Ω)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (f : ℕ) (δ₀ G : ℝ) (p : PT) (K : PT → ℂ) :=
  ∃ (Y : EP → ℝ) (K₀ K₁ : PT → ℂ),
    d.UniProvision hi y a δ₀ (Room.focusedExponent m) v Y ∧
    d.UniOld hi e g (f*2) p v K₀ ∧
    d.UniSignedJump hi e v hσ uσ p a G Y K₁ ∧
    K = uniCombine A (Real.exp y) p K₀ K₁

/-- All boundary observations at this sample and location use the same coefficient. -/
def uniKernel (hi : i ≤ endIndex) (e : s.Shot y) (v : ℕ → Ω)
    {hσ : 0 < σ} (uσ : σ ≤ 1/100) (g : BriefRule q hσ) (a : EarlierDrift)
    (f : ℕ) (δ₀ G : ℝ) (p : PT) : PT → ℂ := by
  classical
  exact if h : ∃ K, d.UniCertificate hi e v uσ g a f δ₀ G p K then h.choose else 0

def uniMajorant (hi : i ≤ endIndex) (y : ℝ) {hσ : 0 < σ} (uσ : σ ≤ 1/100)
    (g : BriefRule q hσ) (a : EarlierDrift) (f : ℕ) (G : ℝ) (p u : PT) :=
  let r := Real.exp y
  stripEnvelope p r g.κ (briefUnit g A (f*2)/r^8) u +
    2*(briefGain q hσ uσ*G*d.uniWeight hi p.2 y a u)

variable {d} {e}

theorem uni_kernel_chosen {hi : i ≤ endIndex} {e : s.Shot y}
    (h : ∃ K, d.UniCertificate hi e v uσ g a f δ₀ G p K) :
    d.UniCertificate hi e v uσ g a f δ₀ G p (d.uniKernel hi e v uσ g a f δ₀ G p) := by
  classical
  rw [uniKernel,dif_pos h]
  exact h.choose_spec

theorem uni_old_bound {hi : i ≤ endIndex} {e : s.Shot y}
    (h : d.UniOld hi e g (f*2) p v M₀) (u : PT) :
    ‖M₀ u‖ ≤ stripEnvelope p (Real.exp y) g.κ (briefUnit g A (f*2)/(Real.exp y)^8) u := by
  have hd := brief_unit_nn g s.pos.le (f*2)
  simpa only [mul_zero,neg_zero,Real.exp_zero,one_mul] using h.1.far
    (by positivity) (Real.exp_pos _) g.hκ u (m₀:=0) (by rw [zero_mul];exact add_nonneg dist_nonneg dist_nonneg)

theorem uni_certificate_bounds {hi : i ≤ endIndex} {e : s.Shot y}
    (h : d.UniCertificate hi e v uσ g a f δ₀ G p M₂) :
    Integrable M₂ ν₂ ∧ (∀ u, ‖M₂ u‖ ≤ d.uniMajorant hi y uσ g a f G p u) ∧
    (∀ u, M₂ u ≠ 0 → u ∈ stripBox p (A^3*(A^3*Real.exp y)) ∨
      u ∈ stripBox (p.2,p.2) (A^3*(A^3*Real.exp y))) := by
  obtain ⟨_,K₀,K₁,_,h₀',h₁,rfl⟩ := h
  refine ⟨uni_combine_integrable h₀'.1.1 h₁.1 A _ _,?_,?_⟩
  · intro u
    rw [uniCombine,Pi.sub_apply]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_indicator_le_norm_self _ _).trans (uni_old_bound h₀' u)
    exact (norm_indicator_le_norm_self _ _).trans (h₁.2.1 u)
  intro u hu
  by_cases hh : u ∈ stripBox p (A^3*(A^3*Real.exp y))
  · exact Or.inl hh
  exact Or.inr (Classical.byContradiction fun ht => hu (uni_combine_vanish
    (by linarith only [s.large]) (Real.exp_pos y) hh ht))

variable {J₀ C₀ F Z : ℝ}

theorem uni_certificate {hi : i ≤ endIndex} {e : s.Shot y}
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
    d.UniCertificate hi e v uσ g a f δ₀ V p (d.uniKernel hi e v uσ g a f δ₀ V p) := by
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
  obtain ⟨K₁,hJ⟩ := uni_signed_jump (e:=e) (p:=p) uσ ht hP hY.1 hh
  exact uni_kernel_chosen ⟨_,Y,K₀,K₁,hY,hK,hJ,rfl⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end