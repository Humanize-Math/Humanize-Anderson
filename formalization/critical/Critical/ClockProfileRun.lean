import Critical.ClockProfileJump

/-! A finite stopped schedule built directly from the smooth contractions
and the actual readings on the two sides of each change of scheme. -/
noncomputable section
namespace Critical.TwoLoop.Profile
open Set
set_option maxHeartbeats 370000

variable {i C N K δ : ℝ}

structure Schedule (i C N K δ : ℝ) where
  ctrl : Control i C N K
  n : ℕ
  positive : 0 < n
  l : ℝ
  r : ℝ
  ω : ℝ
  rate : 0 < ω
  time : ℕ → ℝ
  before : δ*Real.log N ≤ ω*(time 0-l)
  after : δ*Real.log N ≤ ω*(r-time n)
  part : ∀ j, Branch i C N l r ω (time j) (time (j+1))
  node : ℕ → Reading C N
  left : ∀ j, 1/(part j).B (time j) ≤ C*N
  right : ∀ j, 1/(part j).B (time (j+1)) ≤ C*N
  budget : (∑ j ∈ Finset.range n,
    (((part j).read (time j) (left_mem_Icc.mpr (part j).ordered) (left j)).fee (node j) i +
      (node (j+1)).fee
        ((part j).read (time (j+1)) (right_mem_Icc.mpr (part j).ordered) (right j)) i))
    ≤ K*N^(-δ)

namespace Schedule
variable (s : Schedule i C N K δ)

def run : Run where
  n := s.n
  nonempty := s.positive
  p j := (s.part j).arc s.ctrl
  same _ _ := rfl
  time := s.time
  value j := (s.node j).clock i
  large j _ := (s.node j).large s.ctrl
  joins _ _ := ⟨rfl,rfl⟩

def lo (j : ℕ) :=
  (s.part j).read (s.time j) (left_mem_Icc.mpr (s.part j).ordered) (s.left j)

def hi (j : ℕ) :=
  (s.part j).read (s.time (j+1)) (right_mem_Icc.mpr (s.part j).ordered) (s.right j)

def lower (j : ℕ) : Run.Insertions (s.run.value j) (s.run.p j).lo :=
  toll ((s.lo j).fee_bound (s.node j) s.ctrl)

def upper (j : ℕ) : Run.Insertions (s.run.p j).hi (s.run.value (j+1)) :=
  toll ((s.node (j+1)).fee_bound (s.hi j) s.ctrl)

private theorem paid : (∑ j ∈ Finset.range s.n, ((s.lower j).cost + (s.upper j).cost)) ≤
    K*N^(-δ) := by
  simp only [lower,upper,toll_cost]
  exact s.budget

private theorem scale (b t : ℝ) :
    K*price b s.ω s.l s.r t =
    K*b^(5/4:ℝ)+K*s.ω*Real.exp (-s.ω*(t-s.l))+K*s.ω*Real.exp (-s.ω*(s.r-t)) := by
  unfold price
  ring

def observations : s.run.Observations K N δ where
  ω := s.ω
  initial := s.l
  final := s.r
  positive := s.rate
  before := s.before
  after := s.after
  lower := s.lower
  upper := s.upper
  jumps := s.paid
  size _ _ := s.ctrl.limit
  variance j _ t ht := by
    have hc : 0 < C := zero_lt_one.trans_le s.ctrl.unit
    have hn : 0 ≤ N := le_trans (by positivity) s.ctrl.large
    exact ((s.part j).bound t ht).trans (div_le_div_of_nonneg_right s.ctrl.limit hn)
  varError j _ t ht := by
    rw [← s.scale]
    exact ((s.part j).errors s.ctrl s.rate t ht).1
  kinError j _ t ht := by
    rw [← s.scale]
    exact ((s.part j).errors s.ctrl s.rate t ht).2

end Schedule
end Critical.TwoLoop.Profile
