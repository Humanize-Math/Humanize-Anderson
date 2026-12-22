import Critical.JointScanShift
import Critical.AlarmFluxCut

/-! Conversion from the normalized test to the measured coordinates
of a visit, keeping both readings centered independently. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Track v) {j : ℕ} {x : ℝ}

variable {α T : ℝ} (ha : 0 < α)

def sample (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ)
    (f g : EuclideanRealL2) (V : Space Ω → UnitTorusOperator) (z : Space Ω) :=
  v.time * Flux.pair (Flux.input v j ha z f) (Flux.input v j ha z g) (V z)

def comparison (a : Base v) (j : ℕ) (f g : EuclideanRealL2) (z : Space Ω) :=
  centeredKernelStatistic (supply P) (sample ha v j f g (v.effAt j)) z -
    centeredKernelStatistic (supply P)
      (sample ha v j f g ((full v).field a.p a.a)) z

theorem sample_eq (j : ℕ) (e g : Endpoint)
    (he : tsupport e.f ⊆ rareCenteredOpenCell (1/v.radius))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/v.radius))
    (V : Space Ω → UnitTorusOperator) (z : Space Ω) :
    let T := torusTranslationIsometry v.site.z
    sample ha v j e.test g.test V z =
      Flux.pair (T (profile ha v j e he)) (T (profile ha v j g hg)) (V z) := by
  intro T
  have ht : v.time*(v.radius⁻¹*v.radius⁻¹) = 1 := by
    have hh : v.radius^2 = v.time := Real.sq_sqrt (v.p.r.pos _).le
    rw [← sq,inv_pow,hh,mul_inv_cancel₀ (show 0 < v.time from v.p.r.pos _).ne']
  rw [sample,input_eq ha _ _ _ e he,input_eq ha _ _ _ g hg]
  simp only [Flux.pair_apply,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,← mul_assoc,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,mul_zero,sub_zero,add_zero,← mul_assoc]
  rw [← mul_assoc] at ht
  rw [ht,one_mul]

theorem comparison_law (h : v.p.Origin W φ L B) (hmv : MovingProbes m)
    (a : Base v) (j : ℕ) (hj : a.p ≤ v.j-j)
    (e g : Endpoint) (he : tsupport e.f ⊆ rareCenteredOpenCell (1/v.radius))
    (hg : tsupport g.f ⊆ rareCenteredOpenCell (1/v.radius))
    (d : Probe v.radius T)
    (hd : ∀ V, d.eval V = (weight e g)⁻¹ *
      Flux.pair (profile ha v j e he) (profile ha v j g hg) V) (t : ℝ) :
    (supply P).real {z | t < |(weight e g)⁻¹ * comparison ha a j e.test g.test z|} =
      (supply P).real {z | t < |gain a j d z|} := by
  let c := (weight e g)⁻¹
  let F := profile ha v j e he
  let G := profile ha v j g hg
  let T := torusTranslationIsometry v.site.z
  have hc : ∀ V z,
      c * centeredKernelStatistic (supply P) (sample ha v j e.test g.test V) z =
        amount (supply P) c (T F) (T G) V z := by
    intro V z
    simp only [amount,centeredKernelStatistic,sample_eq ha j e g he hg,mul_sub,integral_const_mul]
    rfl
  have hh : ∀ V z, centeredKernelStatistic (supply P) (fun u => d.eval (V u)) z =
      amount (supply P) c F G V z := by
    intro V z
    simp only [centeredKernelStatistic,amount,hd]
    rfl
  have h₀ : v.j-j ≤ (full v).k := Nat.sub_le _ _
  have hx : top v j ∈ Icc ((full v).logRadius (v.j-j)) ((full v).logRadius (v.j-j+1)) :=
    right_mem_Icc.mpr ((full v).ordered _ h₀)
  have heq := coupled_law (full v) h hmv hj h₀ a.inside hx c F G v.site.z t
  dsimp only at heq
  rw [top_field h.regular] at heq
  change (supply P).real {z | t < |c * comparison ha a j e.test g.test z|} = _
  simp only [comparison,gain,reading,mul_sub,hc,hh]
  exact heq

end Critical.Shield.Alarm.OffBall.Source.Scan
