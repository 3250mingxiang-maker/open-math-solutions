/-
Copyright 2026 the authors of this attempt. Licensed under the Apache License, Version 2.0.
-/
module

public import RangeExtend

/-!
# Kernel verification in 24 ranges of set sizes through 999
-/

@[expose] public section

namespace Arxiv.«2612.03591».Bracket

open Finset Support Growth Fifth

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

theorem band513 : check 80000000 513 599 = true := by
  decide +kernel

theorem band600 : check 80000000 600 662 = true := by
  decide +kernel

theorem band663 : check 80000000 663 713 = true := by
  decide +kernel

theorem band714 : check 80000000 714 754 = true := by
  decide +kernel

theorem band755 : check 80000000 755 789 = true := by
  decide +kernel

theorem band790 : check 80000000 790 818 = true := by
  decide +kernel

theorem band819 : check 80000000 819 843 = true := by
  decide +kernel

theorem band844 : check 80000000 844 865 = true := by
  decide +kernel

theorem band866 : check 80000000 866 884 = true := by
  decide +kernel

theorem band885 : check 80000000 885 900 = true := by
  decide +kernel

theorem band901 : check 80000000 901 914 = true := by
  decide +kernel

theorem band915 : check 80000000 915 927 = true := by
  decide +kernel

theorem band928 : check 80000000 928 938 = true := by
  decide +kernel

theorem band939 : check 80000000 939 948 = true := by
  decide +kernel

theorem band949 : check 80000000 949 957 = true := by
  decide +kernel

theorem band958 : check 80000000 958 964 = true := by
  decide +kernel

theorem band965 : check 80000000 965 971 = true := by
  decide +kernel

theorem band972 : check 80000000 972 977 = true := by
  decide +kernel

theorem band978 : check 80000000 978 982 = true := by
  decide +kernel

theorem band983 : check 80000000 983 987 = true := by
  decide +kernel

theorem band988 : check 80000000 988 991 = true := by
  decide +kernel

theorem band992 : check 80000000 992 995 = true := by
  decide +kernel

theorem band996 : check 80000000 996 998 = true := by
  decide +kernel

theorem band999 : check 80000000 999 999 = true := by
  decide +kernel

theorem initial_range : Through 80000000 1000 := by
  have base : Through 80000000 513 := low_start (by decide)
  have h599 := stretch base band513
  have h662 := stretch h599 band600
  have h713 := stretch h662 band663
  have h754 := stretch h713 band714
  have h789 := stretch h754 band755
  have h818 := stretch h789 band790
  have h843 := stretch h818 band819
  have h865 := stretch h843 band844
  have h884 := stretch h865 band866
  have h900 := stretch h884 band885
  have h914 := stretch h900 band901
  have h927 := stretch h914 band915
  have h938 := stretch h927 band928
  have h948 := stretch h938 band939
  have h957 := stretch h948 band949
  have h964 := stretch h957 band958
  have h971 := stretch h964 band965
  have h977 := stretch h971 band972
  have h982 := stretch h977 band978
  have h987 := stretch h982 band983
  have h991 := stretch h987 band988
  have h995 := stretch h991 band992
  have h998 := stretch h995 band996
  have h999 := stretch h998 band999
  exact h999

#print axioms band513
#print axioms band600
#print axioms band663
#print axioms band714
#print axioms band755
#print axioms band790
#print axioms band819
#print axioms band844
#print axioms band866
#print axioms band885
#print axioms band901
#print axioms band915
#print axioms band928
#print axioms band939
#print axioms band949
#print axioms band958
#print axioms band965
#print axioms band972
#print axioms band978
#print axioms band983
#print axioms band988
#print axioms band992
#print axioms band996
#print axioms band999
#print axioms initial_range

end Arxiv.«2612.03591».Bracket
