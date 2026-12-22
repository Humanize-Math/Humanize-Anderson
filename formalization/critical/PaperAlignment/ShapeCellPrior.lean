import Critical.JointCellPrior
import PaperAlignment.ShapeHighPeel
import PaperAlignment.ShapePalette

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Collar
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance segWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1100000


variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {a z₁ T f : ℝ}
theorem segment_peel_window (hf : 0 < f) (ha : 0 < a) :
    ∃ K N₀ : ℝ, 0 < K ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {z₁ : ℝ}, z₁ ≤ 1 →
        SmallPoints (supply P) (r.field j x) (Force.peeling x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
        RoughWindow (supply P) (r.field j x) (Force.peeling x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ (a/2) 1 := by
  obtain ⟨A,b,hA,hb,h⟩ := kernel_cost q (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨D,c,hD,hc,hd⟩ := kernel_cost q (show (0:ℝ) < 1/32 by norm_num)
  obtain ⟨E,hE,hs⟩ := peel_modulus hD
  obtain ⟨K,hK,hg⟩ := point_to_window hA hb hE hf ha
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨M,hM⟩ := eventually_atTop.1 hg
  refine ⟨K,max M (2*N₀),hK,?_⟩
  intro t₀ ht₀ s v ho hlen r j hj x hx z₁ hz₁ hp
  have hn : N₀ ≤ v.p.N := by linarith only [le_of_max_le_right hlen,ho.high]
  have h₂ := (r.interval hx).2
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hw : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact h₂.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h₂)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hN₀ v.p.N hn v.p.i ho.start.low).patch v.p.r _ hj')
  have ht : 4*(radiusTime x/16) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ (Real.exp_pos x).le hw (n := 2)]
  have he := h r ho hj hx hw hπ (Force.peeling x) (by unfold radiusTime; ring) ht
  have he' := hd r ho hj hx hw hπ (half_pos (Force.peeling x)) (by unfold radiusTime; ring)
    (by linarith only [ht])
  exact hM _ (le_of_max_le_left hlen) (Real.exp_pos x) hw (Force.peeling x) hz₁ he
    (fun z => hs x hw hc _ (he' z)) hp




end Critical.Shield.Alarm.OffBall.Source.Scan
end

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segPriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1100000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source


open Scan Force
variable {i : ℕ} {l D A K : ℝ}


theorem segment_prior_entries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (e : TailRange) (he : e.z ≤ 1) :
    ∃ K₀ A : ℝ, 0 < K₀ ∧ 0 < A ∧ ∀ᶠ n in atTop,
      ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = n → AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a →
      roughThreshold e.f n 4 ≤ e.z → ∀ {i}, i < a.r.k → priorSafe a P i →
      ∀ {l}, l ∈ a.r.arc i → ∀ {K}, K₀ ≤ K → PeelPoints a P i l e.f e.z K e.c →
      Entry (supply P) (courseField a i l) l n A := by
  obtain ⟨K₀,N,hK₀,hp⟩ := Scan.segment_peel_window (L := L+1) (B := B) W φ χ m e.strength e.rate
  obtain ⟨C,γ,hc,hγ,hh⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  obtain ⟨D,hD,hd⟩ := Arc.from_window (μ := supply P)
    e.strength e.top (half_pos e.rate) hc hγ
  refine ⟨K₀,D,hK₀,hD,?_⟩
  filter_upwards [hh,eventually_ge_atTop (1:ℝ),eventually_ge_atTop N] with n hh' hn hN
  intro t₀ ht₀ a ha ho hz i hi hs l hl K hk hp'
  subst n
  obtain ⟨_,hm,h₁⟩ := hh' rfl ho hi.le hl
  have he' := on_field ho.origin hi hs hl
  have hr := shrink hp' hk
  unfold PeelPoints at hr
  rw [he'] at hr
  have hw := hp ht₀ ho.origin hN (full (visit hi hs)) i le_rfl l (on_track hi hs hl) he hr
  rw [← he'] at hw
  exact hd (peeling l) hn (Real.exp_pos _) hz hm
    (h₁ (peeling l) (by unfold radiusTime; ring)) hw

theorem segment_uniform_entries (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {a : Course (Space Ω) m}, a.i.length = n →
      AdmissibleRecord W (segment φ χ t₀ ht₀) q m L B J a → ∀ {i}, i ≤ a.r.k → ∀ {l}, l ∈ a.r.arc i →
      ∀ p : ℕ, Arc.Entries (supply P) p (peeling l) (Real.exp l) (courseField a i l) D := by
  obtain ⟨C,γ,hc,hγ,hh⟩ := AdmissibleRecord.shared_kernel
    (W := W) (L := L) (B := B) (J := J) q
    (by norm_num : (0:ℝ) < 1/16) (by norm_num)
  have := Source.loss_nonneg γ
  refine ⟨1+2^16*(C*Source.loss γ),by positivity,?_⟩
  filter_upwards [hh] with n hh'
  intro t₀ ht₀ a ha ho i hi l hl p
  obtain ⟨_,hm,h₁⟩ := hh' ha ho hi hl
  exact Arc.uniform_range (Real.exp_pos _) hγ hc le_rfl (by linarith only [Real.exp_pos l])
    hm (h₁ (peeling l) (by unfold radiusTime; ring))

end PointCut
end Critical.Shield.Method
