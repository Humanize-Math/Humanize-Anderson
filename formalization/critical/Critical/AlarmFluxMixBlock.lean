import Critical.AlarmFluxMixDeck
import Critical.AlarmFluxMixNormalize
import Critical.AlarmFluxMixCubicLimit

/-! A common column estimate reduces the cubic input to four
second moments. The marked column and both mixed positions carry
the same physical power of the radius. -/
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
local notation "μ" => supply P
variable {V U : Space Ω → UnitTorusOperator} {H b K D A E N : ℝ}

open Mass.Force

def Thin (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (x H b A : ℝ) (V : Space Ω → UnitTorusOperator) : Prop :=
  Deck W φ v j x H b V ∧ SecondSlot (supply P) V x A

theorem thin_cost (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ)
    (hH : 0 ≤ H) (hb : 0 < b) (hK : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B →
      1 ≤ v.p.i.length → ∀ {j}, j ≤ v.j → ∀ {x : ℝ},
      x ∈ Icc ((full v).logRadius j) ((full v).logRadius (j+1)) →
      ∀ {i k : ℕ}, 514 ≤ i+k → ∀ {V U : Space Ω → UnitTorusOperator},
      Thin W φ v j x H b (K*tiny v.p.i.length^i) V →
      Thin W φ v j x H b (K*tiny v.p.i.length^k) U →
      volumeCost (pairSource (supply P) V U x) ≤ C*tiny v.p.i.length / v.p.i.length := by
  let R := Deck.rowConstant
  have hR : 0 < R := Deck.rowConstant_pos
  obtain ⟨M,hd⟩ := spatial_cost (half_pos hb)
  let α := b/(256*Real.pi)
  let D := max (128*Real.pi) (12*(1+m.separation φ L B))
  let E := 2*(2*H)*M
  have he : 0 ≤ E := by have := hd.bound; unfold E; positivity
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨C,hc⟩ := spatial_cost (show 0 < α/769 by positivity)
  have hc' := hc.bound
  refine ⟨priceRate ((R*K)^2) E E D α * C,by unfold priceRate; positivity,?_⟩
  intro s v ho hn j hj x hx i k hi V U h g
  have hu := le_max_left (128*Real.pi) (12*(1+m.separation φ L B))
  have hl := le_max_right (128*Real.pi) (12*(1+m.separation φ L B))
  have h₀ : H ≤ 2*H := by linarith
  have h₁ := (h.1.enlarge hH h₀ le_rfl).read ho hj hx (by positivity) hu hl hd
  have h₂ := (g.1.enlarge hH h₀ le_rfl).read ho hj hx (by positivity) hu hl hd
  have h₃ := (h.1.join g.1).read ho hj hx (by positivity) hu hl hd
  have ht := tiny_pos v.p.i.length_pos
  refine pair_rms (A := R*(K*tiny v.p.i.length^i)) (B := R*(K*tiny v.p.i.length^k))
    h.1.field g.1.field h₁ h₂ h₃ (by positivity) (by positivity)
    (h.1.rms hH hb (by positivity) h.2) (g.1.rms hH hb (by positivity) g.2)
    he he hα hn (sq_nonneg _) ?_ hc
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht.le (tiny_small hn) hi) (sq_nonneg (R*K)))
  rw [pow_add]
  ring

def patchField (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x : ℝ) :=
  markResidual (supply P) (J (full v) j x) x

def pulseField (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x : ℝ) :=
  twoLegs ((full v).field j x) (patchField v j x) v.p.a x

structure Four (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (x H b K : ℝ) : Prop where
  ordinary : Thin W φ v j x H b (K*tiny v.p.i.length^255) ((full v).field j x)
  mark : Thin W φ v j x H b (K*tiny v.p.i.length^8) (patchField v j x)
  original : Thin W φ v j x H b (K*tiny v.p.i.length^510) ((full v).velocity j x)
  mixed : Thin W φ v j x H b (K*tiny v.p.i.length^263) (pulseField v j x)

theorem of_four {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {step : ∀ n, (v n).Retained}
    (ho : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    (hH : 0 ≤ H) (hb : 0 < b) (hK : 0 < K)
    (h : ∀ᶠ n in atTop, ∀ j < (step n).k,
      ∀ x ∈ Ioo ((full (v n)).logRadius j) ((full (v n)).logRadius (j+1)),
        Four W φ (v n) j x H b K) : MixedThird step := by
  obtain ⟨C,hC,hc⟩ := thin_cost W φ m L B hH hb hK
  have ht := (tiny_zero.comp hl).const_mul (2*C)
  rw [mul_zero] at ht
  refine ⟨_,ht,?_⟩
  filter_upwards [h,hl.eventually_ge_atTop 1] with n hn h₁
  dsimp only [Function.comp_def]
  intro j hj x hx
  have hh := hn j hj x hx
  have hi := hj.le.trans (step n).prior
  have hx' := Ioo_subset_Icc_self hx
  have h₂ := hc (ho n) h₁ hi hx' (by decide : 514 ≤ 8+510) hh.mark hh.original
  have h₃ := hc (ho n) h₁ hi hx' (by decide : 514 ≤ 255+263) hh.ordinary hh.mixed
  have hg := (sym_fields (full (v n)) (ho n) hi hx').2
  rw [cubicAt,scaled_cubic _ _ hg,price_smul (Mass.pos _).le]
  have hu := tiny_pos (v n).p.i.length_pos
  refine mul_le_mul_of_nonneg_left ((volumeCost_add_le _ _).trans
    ((add_le_add h₂ h₃).trans (le_add_of_le_of_nonneg ?_ (by positivity)))) (Mass.pos x).le
  unfold length
  ring_nf
  exact le_rfl

end Critical.Shield.Alarm.OffBall.Source.Mark
