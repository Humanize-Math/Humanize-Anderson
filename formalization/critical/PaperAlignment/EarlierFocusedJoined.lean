import PaperAlignment.EarlierFocusedSums

/-! Join the mesoscopic and far regimes without any restrictions on the two observation points. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedJoinedUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3500000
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

variable {V : Input} {γ η Z E K' : ℝ} {e}

variable {r U δ δ₀ : ℝ} {b : UnitTorus}
variable {a g : EarlierDrift} {hi : i ≤ endIndex} {X : TangentV} {Z₁ Z₂ Z₃ Z₄ Z₅ : ℝ}


variable {p : PT} {ν K₂ H₁ u : ℝ} {hk₀ : k < endIndex} {g₀ : TrueRule q}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "pairμ" => ((ℕ → Ω) × (ℕ → Ω))
variable {D₁ D₂ : Set (ℕ → Ω)}

open scoped ProbabilityTheory
variable {χ D₀ γ₀ ρ v Z₀ : ℝ} {a₁ a₂ : EarlierDrift}

variable {T τ : ℝ}

def JumpRange (d : Board s w N θ M) (e : s.Shot y) (X : TangentV) (k : ℕ)
    (H K₀ τ R : ℝ) :=
  ∀ {l : ℕ}, k ≤ l → l ≤ k+1 → ∀ (hl : l ≤ endIndex) (p : PT),
    let V := d.rowEntry hl X e.bound e.arc p
    ∀ u : ℝ, 0 ≤ u →
      let S := R*(Real.exp (-(τ*u))*d.paperMajor X H k) + Real.exp (-(K₀+2)*A)*H
      (u*Real.exp y ≤ dist p.1 p.2 → Bound ν₀ 128 V S) ∧
      ∀ U : ℝ, u*Real.exp y ≤ U →
        (motionBoundary φ m ≤ u → ∀ j < l, u/2*Real.exp y + motionWindow M N θ * rad j ≤ U) →
          Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U p.1)).space] z) S

theorem jump_cost_mono {Q G : ℝ} (hQ : 0 ≤ Q) (hT : 2 ≤ T) (hG : G ≤ 2*T)
    (ht : τ*u - τ*D₀ ≤ δ*v) :
    G*(Real.exp (-(δ*v))*Q) ≤ (2*T*Real.exp (τ*D₀))*(Real.exp (-(τ*u))*Q) := by
  have he : Real.exp (-(δ*v)) ≤ Real.exp (τ*D₀)*Real.exp (-(τ*u)) := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [ht])
  have ht₀ : 0 ≤ T := by linarith only [hT]
  exact (mul_le_mul hG (mul_le_mul_of_nonneg_right he hQ)
    (by positivity) (by positivity)).trans_eq (by ring)

theorem jump_ranges {e : s.Shot y}
    (hk : k ≤ endIndex) (hH : 0 ≤ H₁) (hQ : Real.exp (-A)*H₁ ≤ d.paperMajor X H₁ k)
    (hK : 2 ≤ K₀) (hP : JumpPace g₀ g n η χ γ E ρ) (hZ : 0 ≤ Z₀)
    (_hE : 16 ≤ E) (hA : E ≤ A) (hD : 2 ≤ D₀)
    (ht : 0 < τ) (hρ : τ ≤ ρ/960) (hδ : τ ≤ δ) (hg : τ ≤ γ₀)
    (hn : d.JumpRows e X k n f g₀ g H₁ κ η K₀ K₀ (Z₀*d.paperMajor X H₁ k) D L χ γ D₀)
    (hb : d.JumpFar e X k H₁ K₀ E δ γ₀) :
    let T := jumpShortFactor φ m g₀ g N θ A κ η ρ Z₀ D L n f
    d.JumpRange e X k H₁ K₀ τ (2*T*Real.exp (τ*D₀)) := by
  intro T l hl hl' hl₀ p V u hu S
  let Q := d.paperMajor X H₁ k
  have h₀' : 0 ≤ Q := (d.charge_nn hk X).trans (d.charge_le_paperMajor hk X hH)
  have hT : 2 ≤ T := le_max_left _ _
  have hD₀ : 0 ≤ τ*D₀ := mul_nonneg ht.le (by linarith only [hD])
  have hA₂ : E*A ≤ A^2 := by rw [sq];exact mul_le_mul_of_nonneg_right hA s.pos.le
  have hB := hb hl' hl₀ p
  have hshort {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ E*A) :=
    jump_short_amount (D:=D) (L:=L) (κ:=κ) (f:=f) hk hH hQ hK hP hZ hv hv'
  have he := hn hl hl' hl₀ p
  have hs : 0 ≤ Real.exp (-(K₀+2)*A)*H₁ := by positivity
  have hτ : τ ≤ ρ := by linarith only [hρ,ht]
  have hcost {v : ℝ} (h : τ*u - τ*D₀ ≤ ρ*v) :
      2*(T*(Real.exp (-(ρ*v))*Q)) ≤ S := by
    rw [←mul_assoc]
    exact (jump_cost_mono h₀' hT le_rfl h).trans (le_add_of_nonneg_right hs)
  have hcost' {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ E*A) (_hh : τ*u - τ*D₀ ≤ ρ*v)
      (hd : v*Real.exp y ≤ dist p.1 p.2) : Bound ν₀ 128 V (T*(Real.exp (-(ρ*v))*Q)) :=
    (he.1 v hv (hv'.trans hA₂) hd).mono (hshort hv hv').1
  constructor
  · intro hd
    by_cases h : E*A ≤ u
    · have h₁ := jump_cost_mono h₀' hT (by linarith only [hT] : (1:ℝ) ≤ 2*T)
        (by linarith only [hD₀,mul_le_mul_of_nonneg_right hδ hu] : τ*u - τ*D₀ ≤ δ*u)
      rw [one_mul,←neg_mul δ] at h₁
      exact ((hB u h).1 hd).mono (add_le_add h₁ le_rfl)
    have h₁ : τ*u - τ*D₀ ≤ ρ*u := by linarith only [hD₀,mul_le_mul_of_nonneg_right hτ hu]
    have h₂ := hcost' hu (le_of_not_ge h) h₁ hd
    exact h₂.mono ((le_mul_of_one_le_left h₂.pos (by norm_num : (1:ℝ) ≤ 2)).trans (hcost h₁))
  intro U hU hW
  have hr := Real.exp_pos y
  by_cases hU' : E*A*Real.exp y ≤ U
  · let v := max (E*A) u
    have hv : u ≤ v := le_max_right _ _
    have hv' : v*Real.exp y ≤ U := by unfold v;rw [max_mul_of_nonneg _ _ hr.le];exact max_le hU' hU
    have h₁ := jump_cost_mono h₀' hT (by linarith only [hT] : (2:ℝ) ≤ 2*T)
      (by linarith only [hD₀,mul_le_mul hg hv hu (ht.le.trans hg)] : τ*u - τ*D₀ ≤ γ₀*v)
    rw [←neg_mul γ₀] at h₁
    exact ((hB v (le_max_left _ _)).2 U hv').mono (add_le_add h₁ le_rfl)
  have hu' : u ≤ E*A := le_of_mul_le_mul_right (hU.trans (le_of_not_ge hU')) hr
  have hlocal {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ E*A) (hh : τ*u - τ*D₀ ≤ ρ*v)
      (hd : v*Real.exp y ≤ dist p.1 p.2) :=
    (Twin.jump_cond_cost (rawInfo W (testing U p.1)).le (hcost' hv hv' hh hd)).mono (hcost hh)
  by_cases hU₀ : D₀*Real.exp y ≤ U
  · by_cases hd : dist p.1 p.2 ≤ U/960
    · have h₁ := (he.2 u U hu hU hU₀ ((le_of_not_ge hU').trans
        (mul_le_mul_of_nonneg_right hA₂ hr.le)) hd hW).mono ((hshort hu hu').2 _ U hr hU)
      have h₂ : τ*u - τ*D₀ ≤ ρ*u := by linarith only [hD₀,mul_le_mul_of_nonneg_right hτ hu]
      exact h₁.mono ((le_mul_of_one_le_left h₁.pos (by norm_num : (1:ℝ) ≤ 2)).trans (hcost h₂))
    exact hlocal (by positivity : 0 ≤ u/960) (by linarith only [hu,hu'])
      (by linarith only [hD₀,mul_le_mul_of_nonneg_right hρ hu])
      (by linarith only [hU,le_of_not_ge hd])
  have h₁ := le_of_mul_le_mul_right (hU.trans (le_of_not_ge hU₀)) hr
  exact hlocal (le_refl 0) (hu.trans hu')
    (by linarith only [mul_le_mul_of_nonneg_left h₁ ht.le]) (by rw [zero_mul];exact dist_nonneg)

#print axioms jump_ranges
set_option maxHeartbeats 6100000

theorem jump_rows_physical (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100000000) :
    ∀ᶠ B in atTop, ∀ {K u : ℝ}, SensorSetup W φ m B K u → RestartCover W φ m B K →
      Screens W φ m 2 B (crudePrice m+13) → Alarm.Family m → 103 < m.H → q.δ ≤ β →
      (∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) →
      ∀ K₀ : ℝ, 2 ≤ K₀ → 6*(K₀+2) ≤ historyExponent m →
      ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ (n : ℕ) (D₀ χ γ D V L : ℝ) (a c g : EarlierDrift),
        2 ≤ D₀ ∧ 0 < χ ∧ 0 < γ ∧ 0 < D ∧ 0 ≤ L ∧
        ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ, ∃ κ η : ℝ, 0 < κ ∧ 0 < η ∧ η ≤ κ ∧
        ∀ Z : ℝ, 30 ≤ Z →
        let f := largePower θ (chosenPower Z) (2*n)
        ∃ (g₀ : TrueRule q) (ρ τ : ℝ), 0 < ρ ∧ 0 < τ ∧ ∀ᶠ N in atTop, ∀ {A C : ℝ} {x₀ : State} {s : Gauge W φ m B A}
          (d : Board s (-A,x₀,0) N θ M), Regime C N θ → Trajectory.Body.Safe β (2*J) A x₀ →
          Through (s.sample x₀) P (-β*A) (2*R) → d.FilteredAtEnd →
          ∀ {k : ℕ} (_hk : k < Tangent.Radii.count N A θ) (y : ℝ),
          Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
          (⌊A⌋₊:ℝ)^(f+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
          ∀ (e : s.Shot y) (X : TangentV) {H : ℝ},
          ‖forward (Tangent.Radii.radius N A θ 0) x₀.2.1 X‖ ≤ H →
            let T := jumpShortFactor φ m g₀ g N θ A κ η ρ (jumpFactor a c A n f V) D L n f
            d.JumpRange e X k H K₀ τ (2*T*Real.exp (τ*D₀)) := by
  filter_upwards [jump_observations W φ m hβ,eventually_gt_atTop (0:ℝ)] with B hp hb
  intro K u hs hcover hsc family hh hδ hgauge K₀ hK hK'
  have hK₁ : 0 ≤ K₀ := by linarith only [hK]
  filter_upwards [hp hs hcover hsc family hh hδ hgauge K₀ hK₁ hK',
    jump_far_rows family hh hb hδ hβ hcover hK'] with R hp hf
  filter_upwards [hp,hf] with J hp hf
  obtain ⟨n,D₀,χ,γ,D,V,L,a,c,g,hD₀,hχ,hγ,hD,hL,hp⟩ := hp
  obtain ⟨δ,γ₀,hδ',hγ₀,hf⟩ := hf
  refine ⟨n,D₀,χ,γ,D,V,L,a,c,g,hD₀,hχ,hγ,hD,hL,?_⟩
  intro θ hθ M
  obtain ⟨E,hE,hf⟩ := hf M
  obtain ⟨κ,η,hκ,hη,hη',hp⟩ := hp hθ M
  refine ⟨κ,η,hκ,hη,hη',?_⟩
  intro Z hZ f
  obtain ⟨g₀,hp⟩ := hp K₀ Z hZ
  obtain ⟨ρ,hρ⟩ := jump_pace g₀ g n hη hχ hγ (by linarith only [hE] : 0 < E)
  have hp₀ := hρ.pos
  let τ := min (ρ/960) (min δ γ₀)
  have ht : 0 < τ := by unfold τ; positivity
  refine ⟨g₀,ρ,τ,hp₀,ht,?_⟩
  filter_upwards [hp,hf,eventually_ge_atTop E,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100:ℝ))] with N hp hf hN hlog
  intro A C x₀ s d hr hx hrun hfilter k hk y hl hu hcut e X H hX
  have hh₁ : d.JumpRows e X k n f g₀ g H κ η K₀ K₀
      (jumpFactor a c A n f V*d.paperMajor X H k) D L χ γ D₀ := by
    rw [←jump_factor_mul]
    intro l hj hj'
    exact hp d hr hx hrun hfilter hk y hl hu hcut e X hX hj hj'
  have hH := (norm_nonneg _).trans hX
  have hQ := d.floor_le_paperMajor hk.le X hH hlog
  intro T l hj hj'
  exact jump_ranges (e:=e) hk.le hH hQ hK hρ (jump_factor_nn a c V n f s.pos.le) hE
    (hN.trans d.fit.low) hD₀ ht (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    hh₁ (hf d hr hx hrun hk y hl hu e X hX) hj hj'

#print axioms jump_rows_physical

end Board
end Gauge
end Critical.Shield.Method.Vary