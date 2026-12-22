import PaperAlignment.EarlierUniPairReserve

/-! The same selected tiles work with two independent perturbations. No common input direction is assumed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniPairChainUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {hσ : 0 < σ} {uσ : σ ≤ 1/100} {g : EarlierDrift}
variable {δ₀ C₀ K' : ℝ} {Y₁ Y₂ : EP → ℝ}

variable {J₁ : ℝ}
def UniPairPrefixes (d : Board s w N θ M) (hi : i ≤ endIndex) (e : s.Shot y) (z z' : ℕ → Ω)
    (hσ : 0 < σ) (uσ : σ ≤ 1/100) (a g : EarlierDrift) (x : UnitTorus) (R E G K : ℝ)
    (Y₁ Y₂ : EP → ℝ) :=
  ∀ O O', d.UniRule y hi z O → d.UniRule y hi z' O' →
    let T := d.uniPairValue hσ hi x y a g O O' (Y₁ O) (Y₂ O') E
    let V := G*(3*((T/E)/(Real.exp y)^2))
    let S := A^2*Real.exp y
    0 ≤ T ∧ d.uniMist e i z hσ uσ O ≤ T ∧ d.uniMist e i z' hσ uσ O' ≤ T ∧
    EarlierOn x S (d.uniPrefix i z O (s.grid.firstFace y)) V ∧
    EarlierOn x S (d.uniPrefix i z' O' (s.grid.firstFace y)) V ∧
    EarlierOn x R (d.uniPrefix i z' O' (s.grid.firstFace y) - d.uniPrefix i z O (s.grid.firstFace y)) (K*(V*E))

theorem uni_pair_chain {hi : i ≤ endIndex} {e : s.Shot y}
    (hA : 10 ≤ A) (hn : 1200^(2*n) ≤ A)
    (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(n₀)^2) (hJ₁ : 1 ≤ J₁*(n₀)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1)) (ht : (d.site hi).S ≤ (Real.exp y)^2) (hy : Real.exp y ≤ 1)
    (hU : U ≤ A^2*Real.exp y) (hb : dist b x ≤ U/960)
    (hR : Real.exp y ≤ R) (hT : 1200^(2*n)*R ≤ U/960)
    (hδ : 0 ≤ δ) (hδ₀ : 0 ≤ δ₀)
    (hE : 0 < E) (hd : α ≤ E) (hE' : E ≤ 1) (hc : 1/c ≤ E)
    (hw : Real.exp (-(ω/2*1)) ≤ E) (hw' : Real.exp (-(δ*(1200*R/Real.exp y/10))) ≤ E)
    (hg : 0 ≤ G) (hl : 0 ≤ L)
    (hp : d.RateGates e b z z' U K F G L c ξ)
    (h : d.room.self_of_nhds.EarlierFocusedWindow (obs) b z z' U K' C δ (C'*Real.exp (-ω)))
    (h' : d.room.self_of_nhds.EarlierFocusBulk J₀ C₀ δ₀ a.L a.κ a.γ)
    (h₀' : d.room.self_of_nhds.EarlierReturnGates (obs) b z z' U J₁ g.L g.κ g.γ α)
    (hv : ∀ v, v = z ∨ v = z' →
      d.room.self_of_nhds.Vacant v x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)) ∧
      d.ChangeCells i hi X y n x v)
    (h₁ : d.UniPairReserve hi e z hσ uσ a g δ₀ δ ξ Y₁)
    (h₂ : d.UniPairReserve hi e z' hσ uσ a g δ₀ δ ξ Y₂) :
    d.UniPairPrefixes hi e z z' hσ uσ a g x R E (focusGrowth q.setup.M G L C₀ n)
      (focusChange q.setup.M G L (max C C') n) Y₁ Y₂ := by
  intro O O' ho ho' T V S
  let Z := 3*((T/E)/(Real.exp y)^2)
  let B := focusGrowth q.setup.M G L C₀ n
  let P := d.uniProbe hσ hi x y
  have hm := q.setup.nonneg
  have hU₀ : 0 ≤ U := by linarith only [dist_nonneg (x:=b) (y:=x),hb]
  have hB : 1 ≤ B := one_le_pow₀ (le_add_of_nonneg_right
    (by unfold focusMultiplier focusFactor; positivity))
  have hs : σ ≤ 1/32 := uσ.trans (by norm_num)
  have hP (a : EarlierDrift) (O : EP) : 0 ≤ P a O := uni_probe_nn
  have hY₁ := h₁.cost.nonneg O
  have hY₂ := h₂.cost.nonneg O'
  obtain ⟨hpos,hZ,hl₁,hl₂,hl₃,hv₁,hv₂⟩ :=
    uni_pair_arith (hP a O) (hP g O) (hP a O') (hP g O') (hP g (O-O')) hY₁ hY₂ hE hE' (Real.exp_pos _) hy
  have hN : Z ≤ V := le_mul_of_one_le_left hZ hB
  have hS : A^2*Real.exp y ≤ A^3*Real.exp y := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith only [hA] : 1 ≤ A) (by decide)) (Real.exp_pos _).le
  have hsingle (v) (hv' : v = z ∨ v = z') {Y : EP → ℝ} (O : EP) (ho : d.UniRule y hi v O)
      (hY : d.UniPairReserve hi e v hσ uσ a g δ₀ δ ξ Y)
      (hle : (P a O+Y O)/(Real.exp y)^2 ≤ Z) :
      ∀ j ≤ s.grid.firstFace y, EarlierOn x S (d.uniPrefix i v O j) V := by
    obtain ⟨D,D',hD,hD',he⟩ := hY
    obtain ⟨hf,hq⟩ := hv _ hv'
    have hh := uni_chain hσ hs hA hn hu hJ hk ht hy hδ₀ hg hl hp hU₀ hv' h' hf ho (uni_tiles (e:=e) hq) hD
    have hu : D O ≤ Y O := by
      rw [he]
      exact (le_add_of_nonneg_right (hD'.1.nonneg O)).trans
        (le_add_of_nonneg_right ((d.uni_mist_cost e i v hσ uσ).nonneg O))
    exact fun j hj => (hh.2 j hj).grow (mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right (add_le_add le_rfl hu) (sq_nonneg _)).trans hle) (zero_le_one.trans hB))
  have h₃ := hsingle _ (Or.inl rfl) O ho h₁ hl₁
  have h₄ := hsingle _ (Or.inr rfl) O' ho' h₂ hl₂
  have h₅ := h₁.parts O
  have h₆ := h₂.parts O'
  have h₇ := (uni_relative_fund hσ hs hy ht hE h₅.1 h₆.1).trans hl₃
  have hu₀ : U/960 ≤ A^2*Real.exp y := by linarith only [hU,hU₀]
  obtain ⟨hz,hz'⟩ := And.intro (hv _ (Or.inl rfl)) (hv _ (Or.inr rfl))
  obtain ⟨H,hH,hI,hh,hq⟩ := uni_lit_list (O:=O) (O':=O') (e:=e) hz.2 hz'.2
  have hp' : ∀ j ∈ H, d.UniTandem hi O O' x z z' (U/960) (A^2*Real.exp y) (max C C') δ V ξ E ω j := by
    intro j hj
    have h₈ := mul_le_mul_of_nonneg_right hN hE.le
    refine uni_relative (e:=e) (by linarith only [hA]) hb le_rfl (hu₀.trans hS)
      hδ g.hκ hE hd hE' h (Finset.mem_Ico.mp (hI hj)).2 ?_
      (((h₅.2.2 j (hI hj)).trans hv₁).trans h₈) (((h₆.2.2 j (hI hj)).trans hv₂).trans h₈) (h₇.trans hN)
    obtain ⟨a,ha,ha'⟩ := hh _ hj
    intro u hu' ht'
    exact d.earlier_focus_active hi (hI hj) hA hu hJ₁ hk hz.1 hz'.1 ha ha' hu'
      (by linarith only [dist_triangle b x u,dist_comm u x,hb,ht']) h₀' e
  have hh' := uni_tandem hp
    (by rw [dist_comm];linarith only [hb,hU₀]) (by linarith only [hU₀] : U/960 ≤ U/4)
    hH hq hR hT hu₀ hS (hZ.trans hN) hδ hg hl hE' hc hw hw'
    ho ho' h₃ h₄ hp'
  have hu₁ := mul_nonneg hE.le (add_nonneg (hP a O) (hP g O))
  have hu₂ := mul_nonneg hE.le (add_nonneg (hP a O') (hP g O'))
  have h₁₀ := hP g (O-O')
  refine ⟨hpos,h₅.2.1.trans ?_,h₆.2.1.trans ?_,h₃ _ le_rfl,h₄ _ le_rfl,hh'.2 _ le_rfl⟩
  · change Y₁ O ≤ P g (O-O')+(E*(P a O+P g O)+Y₁ O+(E*(P a O'+P g O')+Y₂ O'))
    linarith only [hu₁,hu₂,h₁₀,hY₂]
  change Y₂ O' ≤ P g (O-O')+(E*(P a O+P g O)+Y₁ O+(E*(P a O'+P g O')+Y₂ O'))
  linarith only [hu₁,hu₂,h₁₀,hY₁]


end Board
end Gauge
end Critical.Shield.Method.Vary
end