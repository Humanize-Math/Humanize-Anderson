import Critical.AlarmMaskContinuum
import Critical.AlarmMaskOperators

/-! A selected estimate for fixed test pairs gives all weak field
comparisons simultaneously. The same subsequence works at every
finite delay and for every source term of the weak equation. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxRecDepth 3500
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}

namespace Series
variable {x : Series v z} {α : ℝ} {ha : 0 < α}

def Envelope (x : Series v z) {α : ℝ} (ha : 0 < α) (h : EuclideanRealL2) : Prop :=
  ∀ k : RareWeakPDETest, ∃ (A : ℝ) (p : ℕ), 0 ≤ A ∧ ∀ (i : ℕ) (g : Coordinates 4 → ℝ)
    (hg : Continuous g) (hc : HasCompactSupport g) (N : ℝ), 0 ≤ N →
    (∀ y, rareProfileWeight y * ‖g y‖ ≤ N) →
    ∀ ε > 0, ∀ᶠ n in atTop,
    ‖⟪x.observed ha i n k.asLp,rareContinuousCompactLp g hg hc⟫_ℝ -
        (∫ y, h y * rareScaledHeatFn (α*x.depth i) k.value y *
           rareEuclideanHeatAtTime (α*x.depth i) (rareContinuousCompactLp g hg hc) y)‖ ≤
        A*((i:ℝ)+1)^p * x.depth i*N+ε

theorem depth_sub (x : Series v z) {ρ : ℕ → ℕ} (ht : StrictMono ρ) (i : ℕ) :
    (x.sub ht).depth i = x.depth i := by
  cases i <;> rfl

private theorem comparison {A N t : ℝ} (p d j : ℕ) (ha : 0 ≤ A) (hn : 0 ≤ N)
    (ht : 0 < t) :
    A*((↑(d+j:ℕ):ℝ)+1)^p*t*N ≤ A*((d:ℝ)+1)^p*((j:ℝ)+1)^p*t*N := by
  push_cast
  rw [mul_assoc A (((d:ℝ)+1)^p),← mul_pow]
  gcongr
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) j)]

private theorem envelope_le {F : ℕ → ℝ} {a b : ℝ}
    (ht : Tendsto F atTop (𝓝 a)) (hb : ∀ ε > 0, ∀ᶠ n in atTop, F n ≤ b+ε) : a ≤ b := by
  by_contra! h
  have hh := le_of_tendsto ht (hb _ (half_pos (sub_pos.mpr h)))
  linarith

theorem Envelope.identify (hf : x.Envelope ha h)
    (hr : ∀ n, (v n).p.Origin W φ L B)
    (hp : Tendsto (fun n => (windows v z n).L) atTop atTop)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) :
    ∃ (ρ : ℕ → ℕ) (hρ : StrictMono ρ), ∀ d,
      (x.sub hρ).Fields d ((x.sub hρ).testing (hp.comp hρ.tendsto_atTop)
        (hj.comp hρ.tendsto_atTop) d ha.le) h := by
  obtain ⟨ρ,T,hρ,hT⟩ := x.observe hr hp hj ha
  refine ⟨ρ,hρ,fun d k => ⟨fun j => T (d+j) k.asLp,?_,?_⟩⟩
  · intro j g
    exact hT (d+j) k.asLp g
  obtain ⟨A,p,hA,hk⟩ := hf k
  refine ⟨A*((d:ℝ)+1)^p,p,by positivity,?_⟩
  intro j g hg hc N hN hgate
  rw [radii_square,depth_sub]
  refine le_trans ?_ (comparison p d j hA hN (x.depth_pos _))
  apply envelope_le ((hT (d+j) k.asLp (rareContinuousCompactLp g hg hc)).sub_const _).norm
  exact fun ε hε => hρ.tendsto_atTop.eventually (hk (d+j) g hg hc N hN hgate ε hε)

end Series
end Critical.Shield.Alarm

