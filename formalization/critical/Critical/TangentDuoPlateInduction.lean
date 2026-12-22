import Critical.TangentDuoFineTerminal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoPlateInductionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

variable {y : ℝ}

open Tangent.Origin Tangent.Radii
variable {g : Gauge W φ m B M}

open Tangent
local notation "Bloc" => Tangent.Match.Velocity Lifts.MatrixData

namespace Board

open Cubic.Feed.Scalar (markPrice)
open Room
local notation "endIndex" => Tangent.Radii.count N M θ
local notation "r₀" => Tangent.Radii.radius N M θ 0
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {H f d₀ : ℝ} {e : State}

open Cubic.Feed (endPrice)
local notation "s₀" => Tangent.Radii.radius M M θ 0

variable {C₀ K₀ : ℝ}

open TwoLoop.Return.Difference
local notation "rtime" => Tangent.Radii.radius N M θ
open scoped ENNReal


open Cubic.Feed (duoScale)

/-- The measured rows recover the whole terminal estimate when each return
estimate is only known under the bounds for earlier observations. -/
theorem tail_prefix (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hb : β ≤ 1/100000000) (hJ : 0 ≤ J)
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hu : 16*θ ≤ ε) (heps : ε ≤ 1/50)
    (C C₀ K₀ H : ℝ) (hc : 1 ≤ C) (hcharge : Reading.charge ≤ C) (hD : 0 ≤ C₀) :
    ∀ᶠ N in atTop, ∀ {M M₀ D₀ f d₀ R u r σ l : ℝ} {g : Gauge W φ m B M}
      {L : Coordinates.Kinetic} {b : ℝ → State}
      (d : Board g (-M,b r,0) N θ M₀) (p : FlatBoard d.room.self_of_nhds θ D₀)
      (_ : PathInputs W φ m B J R f d₀ N M d.small) (_ : PairThresholds C C₀ K₀ H J R β N M θ),
      MeanPath.Interior (g.sample (b r)) P R u → Trajectory.Body.Safe β J M (b r) →
      g.FreeLevel (b r) → 0 < σ → ‖L‖ ≤ 1 → cellMassSpeed M N J σ b r →
      |σ⁻¹*l| ≤ 800/Real.sqrt N → WarmSwitchLaw W φ m B f d₀ M →
      let e := arcDirection b r l (σ • L)
      let Y := readingVelocity (Tangent.Radii.radius M M θ 0) (b r).2.1 e
      d.room.self_of_nhds.PathProbes e (Tangent.Radii.radius N M θ 0) N σ f d₀ →
      d.ActualRows p e σ C₀ K₀ H →
      (∀ i < p.grid.part.count,
        (∀ k ≤ i, p.terminalRows.D k Y ≤ N^(1/50:ℝ)*σ) →
        p.ReturnBounds i Y (b r).2.1 (duoScale N σ)) →
      (∀ i ≤ p.grid.part.count, p.terminalRows.D i Y ≤ N^ε*σ/2) ∧
        ∀ i < p.grid.part.count, p.ReturnBounds i Y (b r).2.1 (duoScale N σ) := by
  have he₀ := tendsto_rpow_atTop hε
  filter_upwards [fine_seeds W φ m B J hb hJ C hε,
    RouteBalance.eventually hθ (endPrice K₀ (markPrice H)),
    (tendsto_rpow_atTop (half_pos hε)).eventually (eventually_ge_atTop (100*C*(4*(1+C₀)))),
    he₀.eventually (eventually_ge_atTop (100*C*(endPrice K₀ 2))),
    he₀.eventually (eventually_ge_atTop (100*C*(1+2*q.setup.loss.K))),
    he₀.eventually (eventually_ge_atTop 8)]
    with N hseed hbal hB' hdrift he hprice
  intro M M₀ D₀ f d₀ R u r σ l g L b d p h t hi hx fr hs hL hmass hsl hl e Y hprob hrows htail
  have hband := coupling_band d.fit hx
  have hg₀ := (h.scalar hi hx fr d.fit).positive
  have hg' : ‖(b r).2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg₀]
    have hu : 64 ≤ N := by linarith only [t.large,d.fit.high]
    nlinarith only [hband.2,mul_le_mul_of_nonneg_right hu (sq_nonneg (b r).2.1),
      sq_nonneg ((b r).2.1-1)]
  have he' : M ≤ Real.exp M := by linarith only [Real.add_one_le_exp M]
  have hsp := jet_speed d.fit hmass hs hL hsl (t.mass.trans he') (t.large.trans he')

  have he'₁ : (1+2*q.setup.loss.K)*σ ≤ N^ε*σ/(100*C) :=
    (le_div_iff₀ (by linarith only [hc] : 0 < 100*C)).mpr
      (by linarith only [mul_le_mul_of_nonneg_right he hs.le])


  have hm := (d.room.self_of_nhds.plate_strength (plate_at_base hx) d.fit).2.1
  have hge : d.room.self_of_nhds.data.g = (b r).2.1 :=
    (values d.room.self_of_nhds.pos (b r) d.room.self_of_nhds.inside).2.1
  rw [hge,le_div_iff₀ g.pos] at hm
  let p₂ := (p.grid.geometry t.last hg₀ hm).budget t.last.ready
  obtain ⟨_,_,hD',hF'⟩ := hseed d p hi hx fr hs hmass hL hsl p₂ hc le_rfl
  let S := N^ε*σ
  let Q := S/(100*C)
  have hlo : 1 ≤ N^(ε/2) := Real.one_le_rpow d.fit.positive.le (half_pos hε).le
  have hc' := zero_lt_one.trans_le hc
  have hn := zero_lt_one.trans d.fit.positive
  have hS : 0 ≤ S := by unfold S; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have h₀ : (N^(ε/2))^2 = N^ε := by
    rw [←Real.rpow_mul_natCast hn.le];push_cast;ring_nf
  have h₁ : N^(ε/2)*(4*(1+C₀)*σ) ≤ Q := by
    unfold Q S
    rw [le_div_iff₀ (by positivity),← h₀]
    linarith only [mul_le_mul_of_nonneg_right hB' (by positivity : 0 ≤ N^(ε/2)*σ)]
  have h₂ : endPrice K₀ 2*σ ≤ Q := (le_div_iff₀ (by positivity : 0 < 100*C)).mpr
    (by unfold S;linarith only [mul_le_mul_of_nonneg_right hdrift hs.le])
  have hR : Reading.charge * (2*(N^(ε/2)*(4*(1+C₀)*σ)) + 2*(endPrice K₀ 2*σ) + Q) ≤ S/8 := by
    have hu' : 0 ≤ endPrice K₀ 2*σ :=
      (norm_nonneg _).trans (hrows.matrix₂ 0 (Nat.zero_le _))
    refine (mul_le_mul hcharge (show 2*(N^(ε/2)*(4*(1+C₀)*σ)) +
      2*(endPrice K₀ 2*σ) + Q ≤ 7*Q from by linarith only [h₁,h₂,hQ])
      (by positivity) hc'.le).trans ?_
    unfold Q
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [mul_nonneg hS hc'.le]
  have htz : ∀ i < p.grid.part.count,
      Fourth.Thermal.Estimate (Real.exp (p.grid.atTime (i+1))^2)
        (p.terminalIncrement i Y) (Real.exp (p.grid.atTime (i+1))^2*Q) := by
    intro i _
    have h₁ := hprob.fourth d.room d.fit t.regular hi hx fr h.evidence hs h.moving t.wide
      hl hg' hsp (p.grid.fit.pos (Nat.zero_le _)) (g.flat_shot p.grid i) (g.flat_shot p.grid (i+1))
      ((p.grid.first_after d.fit).trans (p.grid.ordered (Nat.zero_le _)))
      (p.grid.ordered (Nat.le_succ i)) (p.grid.interval (i+1)).2
    exact h₁.weaken (mul_le_mul_of_nonneg_left he'₁ (sq_nonneg _))


  have hfy : ∀ i ≤ p.grid.part.count, p.warmSignal i Y ≤ 2*p₂.slack S := by
    intro i hi
    induction i with
    | zero => rw [p.warmSignal_zero]; exact hF'
    | succ i ih =>
      have hi' : i < p.grid.part.count := hi
      have hb : p.warmSignal (i+1) Y ≤ p₂.d i*p.warmSignal i Y + p₂.slack S := by
        have ht := (p.warmSignal_estimate i Y).transport (g:=p.terminalSignal (i+1) Y)
          (sq_pos_of_pos (Real.exp_pos (p.grid.atTime i)))
          (sq_pos_of_pos (Real.exp_pos (p.grid.atTime (i+1))))
          ((Fourth.Thermal.cut_bounds i (sq_nonneg _)).2.trans
            (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
              (p.grid.ordered (Nat.le_succ i))) 2)) (htz i hi')
        rw [← div_pow,← inv_div,inv_pow] at ht
        rw [FlatBoard.warmSignal,FlatBoard.warmSignal,Fourth.Thermal.cut_succ]
        exact ht
      have hscale := (p₂.flat_scale hc hi').1
      linarith only [hb,ih hi'.le,mul_le_mul_of_nonneg_right hscale (p.warmSignal_nonneg i Y)]

  have hsuffix : S/2 ≤ N^(1/50:ℝ)*σ := (half_le_self hS).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le d.fit.positive.le heps) hs.le)
  have heal : ∀ i ≤ p.grid.part.count, ∀ k ≤ i, p.terminalRows.D k Y ≤ S/2 := by
    intro i hi'
    induction i with
    | zero =>
      intro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact hD'
    | succ i ih =>
      have hi₀ : i < p.grid.part.count := hi'
      intro k hk
      rcases hk.eq_or_lt with rfl | hk'
      · have hb := htail i hi₀ (fun j hj => (ih hi₀.le j hj).trans hsuffix)
        have hq := grid_enlargement hbal.positive d.fit.low d.fit.high hθ.le hu
          (Real.exp_pos (p.grid.atTime (i+1))) (Real.exp_pos (p.grid.atTime i))
          (p.grid.bounds t.last hi₀).2.2
        have hres := p.warm_charge_residue (i+1) Y (show 0 ≤ S/4 by positivity)
          (fun z => p.posted_late Y (show 0 ≤ 4*(1+C₀)*σ by positivity) hlo hS hq
            (fun j hj => hrows.mass₂ j (hj.trans hi₀)) (fun j hj => hrows.matrix₂ j (hj.trans hi₀))
            (htz i hi₀) hR z (p.fine_posted hbal hθ.le hu hprice d.fit.low d.fit.high hg₀
              hband.1 hs ((ih hi₀.le i le_rfl).trans (half_le_self hS)) (hrows.scalar₂ i hi₀) hb z))
        apply recover_price (p:=p₂) hc hcharge hS hres
        unfold FlatBoard.warmCharge
        have hm' := (hrows.mass₂ _ hi').trans ((le_mul_of_one_le_left
          (by positivity : 0 ≤ 4*(1+C₀)*σ) hlo).trans h₁)
        have hz' := (hrows.matrix₂ _ hi').trans h₂
        change |p.terminalRows.m (i+1) Y| + ‖p.terminalRows.z (i+1) Y‖ +
          p.warmSignal (i+1) Y ≤ 6*Q
        have hf' : p.warmSignal (i+1) Y ≤ 2*Q := hfy _ hi'
        linarith only [hm',hz',hf',hQ]
      · exact ih hi₀.le k (Nat.le_of_lt_succ hk')
  have hfull := heal _ le_rfl
  exact ⟨hfull,fun i hi' => htail i hi'
    (fun j hj => (hfull j (hj.trans hi'.le)).trans hsuffix)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
