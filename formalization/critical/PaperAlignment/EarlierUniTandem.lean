import PaperAlignment.EarlierUniMagnitude

/-! Joint testing with two independent perturbations and one fixed pair of environments. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniTandemUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Alarm.OffBall Alarm.Selection
variable {κ G Y m₀ D δ ξ F c Z γ S U J₀ : ℝ} {w₀ z z' : ℕ → Ω} {H : Finset ℕ}
variable {b : UnitTorus} {d} {e}
local notation "jt" => s.grid.t (j+1)

variable {ω T E α C' : ℝ} {O' : EP}
local notation "r₁" => Real.sqrt (s.grid.t (j+1))
local notation "t₀" => s.grid.t (j+1)

theorem uni_pair_gate {h : s.Room w} {hj : j < s.grid.k} {v v' : Input} {V V' : Op}
    (p : ∀ u, dist u x ≤ 2*R → h.SensorPair hj z z' u K A F ξ G L c)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hZ : 0 ≤ Z) (hc : 1/c ≤ E)
    (hR : Real.sqrt (t₀) ≤ R)
    (hF : earlierFormFee s j v V*ξ ≤ (t₀)*(Z*E))
    (hF' : earlierFormFee s j v' V'*ξ ≤ (t₀)*(Z*E))
    (hu : ∀ a : UnitTorus, dist a x ≤ 5*R → ∀ l, let f := (m.probes (r₁)).p l a
      |h.earlierRow hj z v V f - h.earlierRow hj z' v' V' f| ≤ (t₀)*(C*(Z*E+D)) ∧
      |h.earlierRow hj z' v' V' f| ≤ (t₀)*(C*Z)) :
    earlierWeight s x R j (h.maskRate j z v V) (h.maskRate j z' v' V') ≤
      focusPairMultiplier q.setup.M G L C*(Z*E+D) := by
  have ht := s.grid.pos (j+1)
  have hr := Real.sqrt_nonneg (t₀)
  have h₁ := p x (by rw [dist_self]; linarith only [hr,hR])
  have hg := zero_le_one.trans h₁.cutoff.positive
  have hl := h₁.threshold.nonneg
  have hf := h₁.left.nonneg
  have hc₀ := earlierFormFee_nn s j v V
  have hc₀' := earlierFormFee_nn s j v' V'
  have hc' := zero_lt_one.trans_le h₁.base
  have he : 0 ≤ E := le_trans (by positivity) hc
  refine le_trans ?_ (focus_pair_fee q.setup.nonneg hg hl h₁.base hC ht hZ hD hc hF hF')
  refine mul_le_mul_of_nonneg_left (earlierPeak_le ?_ ?_) (div_nonneg q.setup.nonneg ht.le)
  · unfold earlierRateFee; positivity
  intro u hu'
  rw [ContinuousMap.sub_apply,abs_sub_comm,←Real.norm_eq_abs]
  exact (p u (by linarith only [hR,hu',hr])).earlier_rate v v' V V' (by positivity)
    (by positivity) (fun a h₁ => hu a (by linarith only [hu',h₁,hR,dist_triangle a u x,hr]))

def UniTandem (d : Board s w N θ M) (hi : i ≤ endIndex) (O O' : EP)
    (x : UnitTorus) (z z' : ℕ → Ω) (T S C δ Z ξ E ω : ℝ) (j : ℕ) :=
  let a := s.scheduled d.fit d.small hi
  let σ := (1:ℝ)
  let cost := fun U : EP => earlierFormFee s j U.2.1 (U.2.2 j)*Real.exp (-ξ*A)
  let tail := fun w₀ U => ‖d.uniPrefix i w₀ U j‖*Real.exp (-(δ/2*(S/(Real.sqrt (s.grid.t (j+1)))/10)))
  cost O ≤ (s.grid.t (j+1))*(Z*E) ∧ cost O' ≤ (s.grid.t (j+1))*(Z*E) ∧
  tail z O ≤ Z*E ∧ tail z' O' ≤ Z*E ∧
  ∀ hj : j < s.grid.k, ∀ u : UnitTorus, dist u x ≤ T → ∀ l,
    let f := (m.probes (Real.sqrt (s.grid.t (j+1)))).p l u
    let g := fun w₀ => d.room.self_of_nhds.selected hj w₀ f
    let old := fun w₀ (U : EP) => d.room.self_of_nhds.earlierFocusedOld hj a.bound a.arc w₀ f U.1
    CompactInput (g z) u (Real.sqrt (s.grid.t (j+1))) ((s.grid.t (j+1))*C) δ ∧
    CompactInput (g z') u (Real.sqrt (s.grid.t (j+1))) ((s.grid.t (j+1))*C) δ ∧
    ‖g z-g z'‖ ≤ (s.grid.t (j+1))*C*Real.exp (-(ω*1)) ∧
    ‖old z O-old z' O'‖ ≤ σ*((s.grid.t (j+1))*(Z*E)) ∧ ‖old z' O'‖ ≤ σ*((s.grid.t (j+1))*Z)

theorem uni_tandem {hi : i ≤ endIndex} {O O' : EP} {e : s.Shot y}
    (g : d.RateGates e b z z' U K F G L c ξ) (hb : dist x b ≤ U/4) (hU : T ≤ U/4)
    (hH : H.card ≤ n)
    (h : simultaneousCharges s x y (Finset.Ico (ind i) (obs)) H (d.uniRate z O) (d.uniRate z' O'))
    (hR : Real.exp y ≤ R) (hT : 1200^n*R ≤ T) (hS : T ≤ S) (hA : S ≤ A^3*Real.exp y)
    (hZ : 0 ≤ Z) (hδ : 0 ≤ δ) (hg : 0 ≤ G) (hl : 0 ≤ L)
    (hE : E ≤ 1) (hc : 1/c ≤ E) (hw : Real.exp (-(ω/2*1)) ≤ E)
    (hw' : Real.exp (-(δ*(1200*R/Real.exp y/10))) ≤ E)
    (h₁ : d.UniRule y hi z O)
    (h₂ : d.UniRule y hi z' O')
    (h₃ : ∀ j ≤ s.grid.firstFace y, EarlierOn x S (d.uniPrefix i z O j) Z)
    (h₄ : ∀ j ≤ s.grid.firstFace y, EarlierOn x S (d.uniPrefix i z' O' j) Z)
    (h₅ : ∀ j ∈ H, d.UniTandem hi O O' x z z' T S C δ Z ξ E ω j) :
    let V := (1+n*focusPairMultiplier q.setup.M G L (focusFactor C))^n*(Z*E)
    innerCharge s x R (Finset.Ico (ind i) (obs)) (d.uniRate z O) (d.uniRate z' O') ≤ V ∧
    ∀ j ≤ s.grid.firstFace y, EarlierOn x R
      (d.uniPrefix i z' O' j - d.uniPrefix i z O j) V := by
  have hm := q.setup.nonneg
  have hr := Real.exp_pos y
  have hr' := hr.trans_le hR
  have he := (Real.exp_pos _).le.trans hw
  have hC : 0 ≤ focusFactor C := by unfold focusFactor; positivity
  have hσ : (0:ℝ) < 1 := zero_lt_one
  apply h.iterate hH hr' hT (hS.trans hA) (mul_nonneg hZ he)
    (C:=focusPairMultiplier q.setup.M G L (focusFactor C))
    (by unfold focusPairMultiplier; positivity)
  intro j hj hj₀ hj₁ r hr₀ hr₁ D hD hP
  obtain ⟨hF,hF',ht₁,ht₂,ho⟩ := h₅ j hj
  have ht := s.grid.pos (j+1)
  have hy := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at hy
  rw [RealAxis.HeatSymbol.time,neg_neg] at hy
  have hy' : Real.sqrt (s.grid.t (j+1)) ≤ Real.exp y :=
    Real.sqrt_le_iff.mpr ⟨hr.le,(s.grid.increasing hj₁ e.bound).trans hy⟩
  have hp (u : UnitTorus) (hu : dist u x ≤ 2*r) := g j hj₁ u (by
    linarith only [hu,hb,hU,hr₀,hr₁,hr',dist_triangle u x b])
  refine uni_pair_gate (v:=O.2.1) (v':=O'.2.1) (V:=O.2.2 j) (V':=O'.2.2 j) hp hC hD hZ hc (hy'.trans (hR.trans hr₀)) hF hF' ?_
  intro u hu l f
  obtain ⟨hf,hf',hd,hd₁,hd₂⟩ := ho (hj₁.trans_le e.bound) u
    (by linarith only [hu,hr₁,hr₀,hr']) l
  have hj' := Finset.mem_Ico.mpr ⟨hj₀,hj₁⟩
  rw [h₁ j hj' (hj₁.trans_le e.bound) f,h₂ j hj' (hj₁.trans_le e.bound) f]
  have hll : Real.exp (-(δ*(1200*r / Real.sqrt (s.grid.t (j+1))/10))) ≤ E := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ?_ (by norm_num)) hδ))) hw'
    exact div_le_div₀ (by linarith only [hr',hr₀] : 0 ≤ 1200*r) (mul_le_mul_of_nonneg_left hr₀ (by norm_num))
      (Real.sqrt_pos.mpr ht) hy'
  have hee := focus_bound_twin (R:=1200*r) (C:=C) (x:=x) (a:=u) (γ:=ω) (V:=1) ht hσ (Real.sqrt_pos.mpr ht)
    (by linarith only [hr₀,hr']) (hr₁.trans hS) (by rw [dist_comm];linarith only [hu])
    hδ hD hZ hE hf hf' hd hP (h₃ j hj₁.le) (h₄ j hj₁.le) ht₁ ht₂ hw hll hd₁ hd₂
  simp only [div_one] at hee
  exact hee

end Board
end Gauge
end Critical.Shield.Method.Vary
end