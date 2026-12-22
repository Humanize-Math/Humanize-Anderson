import Critical.AlarmFluxMixInitial

/-! Initial contribution to the marked response on the genuine
microscopic tape. The prefactor tends to zero as the mesh length grows. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem seed_uniform (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℝ in atTop,
    ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → ∀ {c : ℝ}, v.p.Born W φ L B c → n = v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt n ≤ A →
      ∀ {G : ℝ}, r.Anchored G → G ≤ 1 →
      let x := (full v).logRadius 0
      volumeCost (mixedAt v x 0 x) ≤ radiusTime x * (C/fourthRoot n) := by
  obtain ⟨a⟩ := pair_window W φ m h hmv L B
  obtain ⟨C,d⟩ := spatial_cost (show 0 < a.rate/8 by have := a.pos; positivity)
  obtain ⟨M,K,E,b,hM,_,_,_,hs⟩ := Visit.Retained.start_column_window W φ m L B A hmv
  have hc := d.bound
  have he := a.bound
  have hm := nearSeed_nonneg hM
  let R := C*(8*a.K^2*(2*nearSeed M+a.E))
  let J := (2/(10*q.setup.δ))^2
  have ht := startGap_top a.pos
  refine ⟨R/2+4*J,by unfold R J; positivity,?_⟩
  filter_upwards [hs,ht.eventually (eventually_ge_atTop (128*Real.pi)),
    ht.eventually (eventually_ge_atTop (12*(1+m.separation φ L B))),
    eventually_ge_atTop a.N,eventually_ge_atTop (1:ℝ)] with n h₀ h₁ h₂ hn hu
  intro s v r ho c hb hlen hi ha G hg hg' x
  subst n
  have h₃ := seed_polarized r ho a d hn (h₀ r ho hb rfl hi ha) h₁ h₂
  have h₄ : |r.profile 0 x| ≤ 1/fourthRoot v.p.i.length := by
    have hh := anchored_variance r ho hg hg' (Nat.zero_le _) r.start_left
    rw [tick_same r (Nat.zero_le _),← fourthRoot_two v.p.i.length_pos] at hh
    exact hh.trans (one_div_le_one_div_of_le (Real.exp_pos _)
      (le_self_pow₀ (fourthRoot_ge hu) (by decide)))
  exact (seed_price r ho rfl h₃ h₄).trans_eq (by unfold R J; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark

