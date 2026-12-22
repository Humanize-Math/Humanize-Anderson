import PaperAlignment.EarlierUniEveryPhysical
import PaperAlignment.EarlierUniRectAcross
import PaperAlignment.EarlierUniRectOrders
import PaperAlignment.EarlierUniScalarBoundary

/-! Keep the conditional estimate and the deterministic common-input comparison with a common probability budget. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniBoundaryLawUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm.OffBall Alarm.Selection

theorem rect_bracket (a : ℕ → ℝ) {x : ℝ} {n : ℕ} (hn : 0 < n)
    (hx : a 0 ≤ x) (hu : x ≤ a n) :
    ∃ k < n, a k ≤ x ∧ x ≤ a (k+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : a n ≤ x
    · exact ⟨n,Nat.lt_succ_self n,h,hu⟩
    have hn' : 0 < n := Nat.pos_of_ne_zero (by intro h'; subst n; exact h hx)
    obtain ⟨k,hk,h₁,h₂⟩ := ih hn' (lt_of_not_ge h).le
    exact ⟨k,hk.trans n.lt_succ_self,h₁,h₂⟩

/-- S works at every observation scale and for all velocities. For each fixed
observation scale and velocity, all entry locations and all positive
comparison radii in either regime use the same event, up to a marginal
null set. The estimate under the original local coupling is retained. -/
theorem T_earlier_law {p₀ : ℝ} (hp₀ : 0 < p₀) (K₂ : ℝ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) {H : ℝ} (hH : 0 ≤ H) {Hₘ : ℝ} (hHₘ : 0 < Hₘ) :
    ∀ᶠ β in 𝓝[>] (0:ℝ), ∀ᶠ B in atTop, ∃ (q : Plan β) (m : Method q.setup)
        (a : EarlierDrift) (δ₀ : ℝ) (c : ℕ → ℝ), 0 < δ₀ ∧ (∀ n, 0 ≤ c n) ∧ H ≤ historyExponent m ∧
      ∀ᶠ R in atTop, ∀ᶠ C in atTop, ∀ᶠ Λ₁ in atTop, ∃ n n₀ l : ℕ, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
      ∀ {M : ℝ}, 0 < M → ∀ Z : ℝ, 30 ≤ Z →
      let f := largePower θ (chosenPower Z) (2*n)
      Z < (f:ℝ) ∧ ∀ {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100), ∃ (g : BriefRule q hσ) (b₀ g₁ : EarlierDrift) (δ χ B₀ D₅ : ℝ),
        0 < δ ∧ 0 < χ ∧ 0 ≤ B₀ ∧ 1 ≤ D₅ ∧
        ∃ (j : ℕ) (D₀ γ η : ℝ), 1 ≤ D₀ ∧ 0 < γ ∧ 0 < η ∧
        ∃ cP : ℕ, ∀ ε ∈ Ioc (0:ℝ) 1, ∀ᶠ A in atTop, UniPolynomial g b₀ a g₁ uσ (c n) B₀ A f j cP ∧
        ∃ s : Gauge W φ m B A,
          ∀ {c₀ Q d₀ : ℝ}, Amplitude.Working β Hₘ (⌊A⌋₊:ℝ) A c₀ Q d₀ →
          let x₀ := Amplitude.state c₀ Q d₀
          Through (s.sample x₀) P (-β*A) (2*R) →
          let N := (⌊A⌋₊:ℝ)
          ∃ d : Board s (-A,x₀,0) N θ M,
          let r := Tangent.Radii.radius N A θ 0
          let G := Real.sqrt Q
          ∃ a₁ b₁, d.ScalarStart C Λ₁ ε c₀ Q d₀ a₁ b₁ ∧
          ∃ (S : Set (ℕ → Ω)) (Y : (ℕ → Ω) → ℝ),
          MeasurableSet S ∧ S ⊆ d.good ∧ (ν₀).real Sᶜ ≤ Real.exp (-H*N) ∧
          RectLp ν₀ p₀ Y (bareCost q A ((f+2)*2+4) (((f+2)*2+4)*l)) ∧
          ∀ r' : ℝ, r ≤ r' → r' ≤ Tangent.Radii.radius N A θ (Tangent.Radii.count N A θ) →
          let y := Real.log r'
          ∃ k : ℕ, ∃ hk : k < Tangent.Radii.count N A θ,
          Tangent.Radii.radius N A θ k ≤ r' ∧ r' ≤ Tangent.Radii.radius N A θ (k+1) ∧
          Real.exp y = r' ∧ s.Shot y ∧
          (r' ≤ N^(f+2) * r → ∀ e : s.Shot y,
           d.BriefBare e hσ Sᶜ n₀ Y ∧
           ∀ l μ t u : ℝ,
             let X := Amplitude.startTrial r c₀ G d₀ a₁ b₁ l μ t u
             let H := Amplitude.startSize G (N^(-1/50:ℝ)) l μ t u
             d.RectLpBare e hσ p₀ (cP+1) X S H γ η D₀ (K₂+1)) ∧
          (N^(f+2) * r ≤ r' → ∀ e : s.Shot y, ∀ l μ t u : ℝ,
            let X := Amplitude.startTrial r c₀ G d₀ a₁ b₁ l μ t u
            let H := Amplitude.startSize G (N^(-1/50:ℝ)) l μ t u
            ∃ err : (ℕ → Ω) → ℝ,
              RectLp ν₀ p₀ err (Real.exp (-K₂*N)*H) ∧
              RectLpCost P p₀ (fun v => err v.1 + err v.2) (Real.exp (-K₂*N)*H) ∧
              (∀ (b : UnitTorus) (U : ℝ), RectLp (twins W (testing U b)) p₀
                (fun v => err v.1 + err v.2) (Real.exp (-K₂*N)*H)) ∧
              d.UniSelected hk e X uσ g a n cP Z δ₀ (c n) S err ∧
              d.UniClipTwins hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅
                Sᶜ Sᶜ Sᶜ err ∧
              d.PinnedPointwise hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅ S err ∧
              d.RectPointwise hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅ S err ∧
              d.RectAcross hk e X hσ uσ g b₀ a g₁ n cP Z (c n) B₀ δ₀ δ χ D₅ S err) := by
  let ρ := ⌈p₀⌉₊
  have hρ : ρ ≠ 0 := (Nat.ceil_pos.mpr hp₀).ne'
  have hρ' : p₀ ≤ (ρ:ℝ) := Nat.le_ceil _
  filter_upwards [T_scalar_init_every hρ (K₂+1) W φ (by linarith : 0 ≤ H+1) hHₘ] with β hβ
  filter_upwards [hβ] with B hB
  obtain ⟨q,m,K,a,δ₀,c,hδ₀,hc,hcap,h⟩ := hB
  refine ⟨q,m,a,δ₀,c,hδ₀,hc,(by linarith only [hcap]),?_⟩
  filter_upwards [h] with R h
  filter_upwards [h] with C h
  filter_upwards [h] with Λ₁ h
  obtain ⟨n,n₀,l,h⟩ := h
  refine ⟨n,n₀,l,?_⟩
  intro θ hθ hθ' M hM Z hZ f
  obtain ⟨hf,h⟩ := h hθ hθ' hM Z hZ
  refine ⟨hf,?_⟩
  intro σ hσ uσ
  obtain ⟨g,b₀,g₁,δ,χ,B₀,D₅,hδ,hχ,hB₀,hD₅,j,D₀,γ,η,hD₀,hγ,hη,cP,h⟩ := h hσ uσ
  refine ⟨g,b₀,g₁,δ,χ,B₀,D₅,hδ,hχ,hB₀,hD₅,j,D₀,γ,η,hD₀,hγ,hη,cP,?_⟩
  intro ε hε
  obtain ⟨N₀,hgrid⟩ := eventually_atTop.1 (Tangent.Radii.regime (le_refl (0:ℝ)) hθ hθ')
  filter_upwards [h ε hε,eventually_ge_atTop (16:ℝ),eventually_ge_atTop (N₀+1)] with A h hA hn
  obtain ⟨hpoly,s,h⟩ := h
  refine ⟨hpoly,s,?_⟩
  intro c₀ Q d₀ hw x₀ hrun N
  obtain ⟨d,a₁,b₁,hstart,hgood,hs,Λ,Λ',Y,hΛ₀,hΛ',hΛ₁,hΛ₂,hY,hbare,
    D,D',D'',hD,h₁,hD',h₂,hD'',h₃,hlong⟩ := h hw hrun
  let S := d.uniGood Λ Λ' D D' D''
  have hS := d.uni_good_measured hΛ₀ hΛ₁ hD hD' hD''
  have hN : N₀ ≤ N := by unfold N; linarith only [hn,Nat.lt_floor_add_one A]
  have hfinal : S ⊆ d.good := fun z hz => hz.1.1.1.1.1
  have hcost : (ν₀).real Sᶜ ≤ Real.exp (-H*N) := by
    refine (d.uni_good_cost hA hcap hH hgood hΛ' hΛ₂ h₁ h₂ h₃).trans ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left d.fit.low (neg_nonpos.mpr hH))
  refine ⟨d,a₁,b₁,hstart,S,Y,hS,fun z hz => hz.1.1.1.1.1,hcost,rect_lp hρ' hY,?_⟩
  intro r' hr' hu' y
  have hn' : 0 < Tangent.Radii.count N A θ := by exact_mod_cast d.fit.blocks
  obtain ⟨k,hk,hl,hk'⟩ := rect_bracket (Tangent.Radii.radius N A θ) hn' hr' hu'
  have hy : Real.exp y = r' := Real.exp_log ((d.fit.pos (Nat.zero_le _)).trans_le hr')
  have hr := hl.trans_eq hy.symm
  have hu := hy.trans_le hk'
  refine ⟨k,hk,hl,hk',hy,(d.shot_between hk hr hu).1,?_,?_⟩
  · intro hshort' e
    have hshort := hy.trans_le hshort'
    obtain ⟨h₁,h₂⟩ := hbare hk y e hr hu hshort
    refine ⟨⟨?_,h₁.2⟩,?_⟩
    · intro z hz
      have hz' : z ∈ S := not_not.mp hz
      exact h₁.1 z hz'.1.1.1.1.2
    intro l μ t u X H
    have hs₀ := Shot.later_safe d.room.self_of_nhds ((d.shot_between hk hr hu).2.2.trans (d.level_le le_rfl hk (hgrid N hN)))
    have hsafe : S ⊆ d.room.self_of_nhds.safe (s.grid.firstFace y) := by
      intro z hz
      apply hs₀
      rw [← hs]
      exact hfinal hz
    obtain ⟨hu₁,_,hu₂⟩ := rect_bare_pair hS hsafe (h₂ l μ t u)
    exact rect_lp_bare hρ' hS hsafe hu₁ hu₂
  intro hlarge e l μ t u X H
  obtain ⟨_,he⟩ := hlong hk y hr hu (hlarge.trans_eq hy.symm)
  obtain ⟨err,he₁,he₂,h₄,h₅,h₆⟩ := he e l μ t u
  have hs₁ := uni_good_selection hS h₄
  have hs₂ := pinned_pointwise hS hfinal (pinned_good_twins h₅)
  have hs₃ := rect_pointwise hs₁ h₆
  have hp : Real.exp (-(K₂+1)*N)*H+Real.exp (-(K₂+1)*N)*H ≤ Real.exp (-K₂*N)*H := by
    have hh : 2 ≤ Real.exp N := by linarith only [Real.add_one_le_exp N,d.fit.positive]
    have hn₀ : 0 ≤ H := by unfold H Amplitude.startSize; positivity
    rw [←two_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
      (by rw [←Real.exp_add]; congr 1; ring)) hn₀
  have hp' := (le_add_of_nonneg_right he₁.pos).trans hp
  refine ⟨err,rect_lp hρ' (he₁.mono hp'),?_,fun b U => rect_lp hρ' ((he₂ b U).mono hp'),
    hs₁,hs₂.1,hs₂.2,hs₃,rect_across (by linarith only [hA]) hχ hs₃⟩
  intro μ _ h₁ h₂
  exact rect_lp hρ' (((he₁.lift _ h₁).add (he₁.lift _ h₂) hρ).mono hp)

#print axioms T_earlier_law


end Board
end Gauge
end Critical.Shield.Method.Vary
end