import PaperAlignment.EarlierUniMagnitude

/-! One nonnegative input weight and one error seminorm control every admissible perturbation simultaneously. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniChainUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {δ₀ C₀ : ℝ} {Y₁ : EP → ℝ}

def UniTiles (d : Board s w N θ M) (i : ℕ) (y : ℝ) (n : ℕ) (x : UnitTorus) (v : ℕ → Ω) :=
  let I := Finset.Ico (ind i) (s.grid.firstFace y)
  ∃ H : Finset ℕ, H.card ≤ 2*n ∧ H ⊆ I ∧
    (∀ j ∈ H, d.EarlierLit x y v v j) ∧
    ∀ O : EP, simultaneousCharges s x y I H (fun _ => 0) (d.uniRate v O)

include e in
theorem uni_tiles {hi : i ≤ endIndex} {X : TangentV} (h : d.ChangeCells i hi X y n x v) :
    d.UniTiles i y n x v := by
  classical
  unfold UniTiles
  intro I
  obtain ⟨V,hV,hv⟩ := h
  let H := I.filter (d.EarlierLit x y v v)
  have hs : H ⊆ V.image Sigma.fst := by
    intro j hj
    obtain ⟨hj,b,hb,hm⟩ := Finset.mem_filter.mp hj
    let u : (l : ℕ) × Fin (s.grid.tiles l).n := ⟨j,(s.grid.tiles j).label b⟩
    refine Finset.mem_image.mpr ⟨u,?_,rfl⟩
    exact Classical.byContradiction fun hh => (or_self_iff.mp hm) (hv _ hj _ hb hh).1
  have hc : H.card ≤ 2*n := (Finset.card_le_card hs).trans
    (Finset.card_image_le.trans (by omega))
  refine ⟨H,hc,Finset.filter_subset _ _,fun _ hj => (Finset.mem_filter.mp hj).2,?_⟩
  intro O R hR
  apply innerCharge_restrict
  intro j hj hn u hd
  have hg := hd.trans (innerCharge_window e hR (Finset.mem_Ico.mp hj).2)
  have hh : (h₀).mask j v u = 0 := by
    by_contra ht
    exact hn (Finset.mem_filter.mpr ⟨hj,u,hg,Or.inl ht⟩)
  exact (h₀).vanishing _ _ _ _ _ hh

def uniWeight (d : Board s w N θ M) (hi : i ≤ endIndex) (x : UnitTorus) (y : ℝ) (a : EarlierDrift) :=
  stripWarmKernel a.hκ (d.site hi).S (Real.exp y) a.L (Real.exp (2*a.κ)) A (A^3) (x,x)

def uniProbe (d : Board s w N θ M) (hσ : 0 < σ) (hi : i ≤ endIndex) (x : UnitTorus)
    (y : ℝ) (a : EarlierDrift) (O : EP) :=
  ∫ u, d.uniWeight hi x y a u * ‖Reading.shortReport (d.site hi).positive hσ O.1 u‖ ∂ν₂

theorem uni_weight_nn {hi : i ≤ endIndex} {d : Board s w N θ M} (u : PT) :
    0 ≤ d.uniWeight hi x y a u := by
  have ha := s.pos
  exact (strip_warm_mass a.hκ (d.site hi).positive (Real.exp_pos y) (by positivity : 0 < A^3)
    (Real.exp_pos _).le (x,x) a.L A).2.1 u

theorem uni_probe_nn {hi : i ≤ endIndex} {hσ : 0 < σ} :
    0 ≤ d.uniProbe hσ hi x y a O := integral_nonneg fun u => mul_nonneg (uni_weight_nn u) (norm_nonneg _)

theorem uni_fund {hi : i ≤ endIndex} (hσ : 0 < σ) (hσ' : σ ≤ 1/32)
    (hy : Real.exp y ≤ 1) (hw : (d.site hi).S ≤ (Real.exp y)^2) :
    d.uniAbsolute hi O x (Real.exp y) a.L a.κ a.γ ≤
      (d.uniProbe hσ hi x y a O + d.uniLoss hi y a O)/(Real.exp y)^2 := by
  let b := d.site hi
  let r := Real.exp y
  have hr : 0 < r := Real.exp_pos y
  have ha := s.pos
  have hA : 1 ≤ A := by linarith only [s.large]
  have hb : b.S ≤ 1 := hw.trans (pow_le_one₀ hr.le hy)
  have ht : Real.sqrt (b.S/2) ≤ A^3*r := (Real.sqrt_le_iff.mpr
    ⟨hr.le,(half_le_self b.positive.le).trans hw⟩).trans
      (le_mul_of_one_le_left hr.le (one_le_pow₀ hA))
  have hp := strip_warm_paid a.hκ b.positive hb hr
    (by positivity : 0 < A^3) ht hσ hσ' O.1 (by norm_num : (0:ℝ) < 1)
      (Real.exp_pos (2*a.κ)).le (x,x) a.L A
  rw [one_mul] at hp
  unfold uniAbsolute focusUnit
  dsimp only
  rw [div_one]
  refine div_le_div_of_nonneg_right (add_le_add hp ?_) (sq_nonneg _)
  have hb' := (d.site hi).positive
  exact le_mul_of_one_le_left (by unfold pulseLoss;positivity) (Real.one_le_exp_iff.mpr s.pos.le)

theorem uni_chain {hi : i ≤ endIndex} (hσ : 0 < σ) (hσ' : σ ≤ 1/32)
    (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A)
    (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(⌊A⌋₊:ℝ)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1)) (hw : (d.site hi).S ≤ (Real.exp y)^2)
    (hy : Real.exp y ≤ 1) (hδ : 0 ≤ δ₀) (hg : 0 ≤ G) (hl : 0 ≤ L)
    (g : d.RateGates e b z z' U K F G L c ξ) (hU : 0 ≤ U) (hv : v = z ∨ v = z')
    (h' : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (h₁ : d.room.self_of_nhds.Vacant v x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (h₂ : d.UniRule y hi v O)
    (h₃ : d.UniTiles i y n x v)
    (h₄ : d.UniProvision hi y a δ₀ ξ v Y₁) :
    let V := focusGrowth q.setup.M G L C₀ n*
      ((d.uniProbe hσ hi x y a O+Y₁ O)/((Real.exp y)^2))
    innerCharge s x (A^2*Real.exp y) (Finset.Ico (ind i) (s.grid.firstFace y))
      (fun _ => 0) (d.uniRate v O) ≤ V ∧
      ∀ j ≤ s.grid.firstFace y, EarlierOn x (A^2*Real.exp y)
        (d.uniPrefix i v O j) V := by
  intro V
  have ha := s.pos
  have hM : 0 ≤ d.uniProbe hσ hi x y a O := uni_probe_nn
  let Z := (d.uniProbe hσ hi x y a O+Y₁ O)/(Real.exp y)^2
  have hZ := div_nonneg (add_nonneg hM (h₄.1.nonneg O)) (sq_nonneg (Real.exp y))
  obtain ⟨hpay,htail⟩ := (h₄.2 O (Y₁ O)).mp le_rfl
  have hfund : d.uniAbsolute hi O x (Real.exp y) a.L a.κ a.γ ≤ Z :=
    (uni_fund hσ hσ' hy hw).trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl hpay) (sq_nonneg _))
  have ht : Y₁ O ≤ Z := (le_add_of_nonneg_left hM).trans (le_div_iff₀ (by positivity :
      0 < (Real.exp y)^2) |>.mpr
        (mul_le_of_le_one_right (add_nonneg hM (h₄.1.nonneg O)) (pow_le_one₀ (Real.exp_pos _).le hy)))
  obtain ⟨H,hH,hI,hh,hq⟩ := h₃
  have hR₀ := le_mul_of_one_le_left (Real.exp_pos y).le (one_le_pow₀ (by linarith only [hA] : 1 ≤ A) (n:=2))
  have hS₀ : 1200^(2*n)*(A^2*Real.exp y) ≤ A^3*Real.exp y :=
    (mul_le_mul_of_nonneg_right hn (by positivity)).trans_eq (by ring)
  exact uni_magnitude g hU hv hH (hq O) hR₀ hS₀ le_rfl hZ hδ hg hl h₂
    (fun j hj => uni_absolute (e:=e) hA hu hJ hk h₁ h₁
      (Or.inl rfl) hδ a.hκ h' (hI hj) (hh j hj) ((htail j (hI hj)).trans ht) hfund)



end Board
end Gauge
end Critical.Shield.Method.Vary
end