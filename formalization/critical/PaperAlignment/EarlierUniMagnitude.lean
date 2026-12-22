import PaperAlignment.EarlierUniReserve

/-! The same Ritz bounds hold on the entire admissible subspace, without selecting a velocity. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniMagnitudeUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
def UniMagnitude (d : Board s w N θ M) (hi : i ≤ endIndex) (O : EP)
    (x : UnitTorus) (z : ℕ → Ω) (R S C δ Z ξ : ℝ) (j : ℕ) :=
  let V := O.2.1
  let T := O.1
  let a := s.scheduled d.fit d.small hi
  let σ := (1:ℝ)
  earlierFormFee s j V (O.2.2 j)*Real.exp (-ξ*A) ≤ (s.grid.t (j+1))*Z ∧
  ‖d.uniPrefix i z O j‖*Real.exp (-(δ*(R/(Real.sqrt (s.grid.t (j+1)))/10))) ≤ Z ∧
  ∀ hj : j < s.grid.k, ∀ u : UnitTorus, dist u x ≤ S → ∀ l,
    let f := (m.probes (Real.sqrt (s.grid.t (j+1)))).p l u
    CompactInput (d.room.self_of_nhds.selected hj z f) u (Real.sqrt (s.grid.t (j+1))) ((s.grid.t (j+1))*C) δ ∧
    ‖d.room.self_of_nhds.earlierFocusedOld hj a.bound a.arc z f T‖ ≤ σ*((s.grid.t (j+1))*Z)

theorem uni_magnitude {hi : i ≤ endIndex} {e : s.Shot y}
    (g : d.RateGates e b z z' U K F G L c ξ) (hU : 0 ≤ U) (hv : w₀ = z ∨ w₀ = z')
    (hH : H.card ≤ n)
    (h : simultaneousCharges s x y (Finset.Ico (ind i) (obs)) H (fun _ => 0) (d.uniRate w₀ O))
    (hR : Real.exp y ≤ R) (hS : 1200^n*R ≤ S) (hA : S ≤ A^3*Real.exp y)
    (hZ : 0 ≤ Z) (hδ : 0 ≤ δ) (hg : 0 ≤ G) (hl : 0 ≤ L)
    (h₁ : d.UniRule y hi w₀ O)
    (h₂ : ∀ j ∈ H, d.UniMagnitude hi O x w₀ R S C δ Z ξ j) :
    let T := (1+n*focusMultiplier q.setup.M G L (focusFactor C))^n*Z
    innerCharge s x R (Finset.Ico (ind i) (obs)) (fun _ => 0) (d.uniRate w₀ O) ≤ T ∧
    ∀ j ≤ s.grid.firstFace y, EarlierOn x R (d.uniPrefix i w₀ O j) T := by
  intro T
  have hm := q.setup.nonneg
  have hr := Real.exp_pos y
  have hr' := hr.trans_le hR
  have hc : 0 ≤ focusFactor C := by unfold focusFactor; positivity
  have hσ : 0 < (1:ℝ) := zero_lt_one
  suffices hh : innerCharge s x R (Finset.Ico (ind i) (obs)) (fun _ => 0) (d.uniRate w₀ O) ≤ T ∧
      ∀ j ≤ s.grid.firstFace y, EarlierOn x R
        (focusPart s (ind i) j (d.uniRate w₀ O) - focusPart s (ind i) j (fun _ => 0)) T by
    refine ⟨hh.1,fun j hj => ?_⟩
    simpa only [focusPart_zero,sub_zero] using hh.2 j hj
  apply h.iterate hH hr' hS hA hZ (C:=focusMultiplier q.setup.M G L (focusFactor C))
    (by unfold focusMultiplier; positivity)
  intro j hj hj₀ hj₁ r hr₀ hr₁ D hD hT
  rw [focusPart_zero,sub_zero] at hT
  obtain ⟨hF,he,ho⟩ := h₂ j hj
  have hp := g j hj₁ b (by rw [dist_self]; positivity)
  have ht := s.grid.pos (j+1)
  have hw := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at hw
  rw [RealAxis.HeatSymbol.time,neg_neg] at hw
  have hw' : Real.sqrt (s.grid.t (j+1)) ≤ r := le_trans
    (Real.sqrt_le_iff.mpr ⟨hr.le,(s.grid.increasing hj₁ e.bound).trans hw⟩) (hR.trans hr₀)
  have hv' : d.room.self_of_nhds.Panel (hj₁.trans_le e.bound) w₀ A F (Real.exp (-ξ*A)) := by
    rcases hv with rfl | rfl
    · exact hp.left
    exact hp.right
  refine earlier_focus_single_gate (v:=O.2.1) (V:=O.2.2 j) hv' hp.probes hp.cutoff hp.threshold hc hD hZ hw' hF ?_
  intro u hu l f
  obtain ⟨hf,ho'⟩ := ho (hj₁.trans_le e.bound) u (by linarith only [hu,hr₁,hr₀,hr']) l
  rw [h₁ j (Finset.mem_Ico.mpr ⟨hj₀,hj₁⟩) (hj₁.trans_le e.bound) f]
  rw [←div_one (-_ : ℝ)]
  refine focus_bound_single (R:=1200*r) (C:=C) (x:=x) (a:=u) ht hσ (Real.sqrt_pos.mpr ht)
    (by linarith only [hr₀,hr']) (by rw [dist_comm];linarith only [hu])
    hδ hD hZ hf hT ?_ ho'
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [hr₀,hr'])
      (Real.sqrt_nonneg _)) (by norm_num)) hδ))) (norm_nonneg _)).trans he

def uniAbsolute (d : Board s w N θ M) (hi : i ≤ endIndex) (O : EP)
    (x : UnitTorus) (r L κ γ : ℝ) :=
  let T := O.1
  let b := d.site hi
  focusUnit (r^2) b.S A L κ γ ((1:ℝ))
    (Real.exp (2*κ)*focusRms b.positive T ((1:ℝ)) x (A^3*r) κ) (b.S*‖T‖)

theorem uni_tail_parts {D : ℝ} (hj' : j < s.grid.k)
    (hδ : 0 ≤ δ) (hr : Real.sqrt (s.grid.t (j+1)) ≤ Real.exp y)
    (h : d.uniTail i w₀ δ ξ j O ≤ D) :
    earlierFormFee s j (O.2.1) (O.2.2 j)*Real.exp (-ξ*A) ≤ (s.grid.t (j+1))*D ∧
    ‖d.uniPrefix i w₀ O j‖*Real.exp (-(δ*(A^2*Real.exp y/(Real.sqrt (s.grid.t (j+1)))/10))) ≤ D := by
  let V := O.2.1
  have hh := earlierFormFee_nn s j V (O.2.2 j)
  have ht := s.startTime_pos
  have ht' := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  unfold uniTail at h
  constructor
  · have hh' := (le_add_of_nonneg_right (by positivity)).trans h
    exact (div_le_iff₀' ht).mp hh' |>.trans
      (mul_le_mul_of_nonneg_right (s.grid.first _ hj') (le_trans (div_nonneg (mul_nonneg hh (Real.exp_pos _).le) ht.le) hh'))
  have hh' : A^2 ≤ A^2*Real.exp y/(Real.sqrt (s.grid.t (j+1))) :=
    (le_div_iff₀ ht').mpr (mul_le_mul_of_nonneg_left hr (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh' (by norm_num)) hδ))) (norm_nonneg _)).trans
    ((le_add_of_nonneg_left (div_nonneg (mul_nonneg hh (Real.exp_pos _).le) ht.le)).trans h)

include e in
theorem uni_absolute {hi : i ≤ endIndex}
    (hA : 10 ≤ A) (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(n₀)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1))
    (hv : d.room.self_of_nhds.Vacant z x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (hv' : d.room.self_of_nhds.Vacant z' x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (hV : w₀ = z ∨ w₀ = z') (hδ : 0 ≤ δ) (hκ : 0 < κ)
    (h : d.room.self_of_nhds.EarlierFocusBulk J₀ C δ L κ γ)
    (hj : j ∈ Finset.Ico (ind i) (s.grid.firstFace y))
    (hj' : d.EarlierLit x y z z' j)
    (h₁ : d.uniTail i w₀ δ ξ j O ≤ Z)
    (h₂ : d.uniAbsolute hi O x (Real.exp y) L κ γ ≤ Z) :
    d.UniMagnitude hi O x w₀ (A^2*Real.exp y) (A^3*Real.exp y) C δ Z ξ j := by
  obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hj
  have hj₀ : j ∈ Finset.Ico (ind i) (ind (k+1)) := Finset.mem_Ico.mpr ⟨hl,hh.trans_le hk⟩
  have hv₀ : d.room.self_of_nhds.Vacant w₀ x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)) :=
    hV.elim (fun h => h.symm ▸ hv) (fun h => h.symm ▸ hv')
  have hs : (d.site hi).S ≤ jt ∧ (d.site hi).S ≤ J₀*(s.grid.t (j+1)) := by
    obtain ⟨a₀,ha₀,h₃|h₃⟩ := hj'
    · exact d.earlier_focus_band hi hj₀ hA hu hJ hv ha₀ h₃
    exact d.earlier_focus_band hi hj₀ hA hu hJ hv' ha₀ h₃
  have ht := (s.grid.onArc e.bound e.arc).before
  change s.grid.t (s.grid.firstFace y) ≤ RealAxis.HeatSymbol.time (-y) at ht
  rw [RealAxis.HeatSymbol.time,neg_neg] at ht
  have hτ := (s.grid.increasing hh e.bound).trans ht
  have hr := Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hτ⟩
  obtain ⟨h₄,h₅⟩ := uni_tail_parts (hh.trans_le e.bound) hδ hr h₁
  refine ⟨h₄,h₅,?_⟩
  intro hj₁ a ha l f
  obtain ⟨h₆,h₇⟩ := h j hj₁ w₀ a l
  have hp : d.room.self_of_nhds.EarlierFocusedPrice hj₁
      (s.scheduled d.fit d.small hi).bound (s.scheduled d.fit d.small hi).arc
      a f w₀ w₀ L κ γ 1 := by
    intro σ hσ
    exact h₇ (ind i) hl _ (s.scheduled d.fit d.small hi).arc hs.1 hs.2
      (d.earlier_focus_vacant hi (hh.trans_le hk) hA hu hr hv₀ ha) hσ
  have hs' := hr.trans (le_mul_of_one_le_left (Real.exp_pos y).le
    (one_le_pow₀ (by linarith only [hA] : 1 ≤ A) (n:=3)))
  exact ⟨h₆,hp.single (T:=O.1) hτ hs' hκ (by norm_num : (0:ℝ) < 1) ha h₂⟩



end Board
end Gauge
end Critical.Shield.Method.Vary
end